/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS100Core

/-!
# Mixed Even Chunk 3 for `[0.5145,0.515]x[1.368,1.3695]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `sms1_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms1_00_ev6_0 :
    sms1_00_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_1 :
    sms1_00_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_2 :
    sms1_00_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_3 :
    sms1_00_evBoxOk 6 ⟨901, 905, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_4 :
    sms1_00_evBoxOk 6 ⟨905, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_5 :
    sms1_00_evBoxOk 6 ⟨909, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_6 :
    sms1_00_evBoxOk 6 ⟨913, 917, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_7 :
    sms1_00_evBoxOk 6 ⟨917, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_8 :
    sms1_00_evBoxOk 6 ⟨921, 925, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_9 :
    sms1_00_evBoxOk 6 ⟨925, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_10 :
    sms1_00_evBoxOk 6 ⟨929, 933, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_11 :
    sms1_00_evBoxOk 6 ⟨933, 937, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_12 :
    sms1_00_evBoxOk 6 ⟨937, 941, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_13 :
    sms1_00_evBoxOk 6 ⟨941, 945, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_14 :
    sms1_00_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_15 :
    sms1_00_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_16 :
    sms1_00_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_17 :
    sms1_00_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_18 :
    sms1_00_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_19 :
    sms1_00_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_20 :
    sms1_00_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_21 :
    sms1_00_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_22 :
    sms1_00_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_23 :
    sms1_00_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_24 :
    sms1_00_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_25 :
    sms1_00_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_26 :
    sms1_00_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_27 :
    sms1_00_evBoxOk 6 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_28 :
    sms1_00_evBoxOk 6 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_29 :
    sms1_00_evBoxOk 6 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_30 :
    sms1_00_evBoxOk 6 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_31 :
    sms1_00_evBoxOk 6 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_32 :
    sms1_00_evBoxOk 6 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_33 :
    sms1_00_evBoxOk 6 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_34 :
    sms1_00_evBoxOk 6 ⟨1025, 1029, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_35 :
    sms1_00_evBoxOk 6 ⟨1029, 1033, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_36 :
    sms1_00_evBoxOk 6 ⟨1033, 1037, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_37 :
    sms1_00_evBoxOk 6 ⟨1037, 1041, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_38 :
    sms1_00_evBoxOk 6 ⟨1041, 1045, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_39 :
    sms1_00_evBoxOk 6 ⟨1045, 1049, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_40 :
    sms1_00_evBoxOk 6 ⟨1049, 1053, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_41 :
    sms1_00_evBoxOk 6 ⟨1053, 1057, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_42 :
    sms1_00_evBoxOk 6 ⟨1057, 1061, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_43 :
    sms1_00_evBoxOk 6 ⟨1061, 1065, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_44 :
    sms1_00_evBoxOk 6 ⟨1065, 1069, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_45 :
    sms1_00_evBoxOk 6 ⟨1069, 1073, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_46 :
    sms1_00_evBoxOk 6 ⟨1073, 1081, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_47 :
    sms1_00_evBoxOk 6 ⟨1081, 1089, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_48 :
    sms1_00_evBoxOk 6 ⟨1089, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_49 :
    sms1_00_evBoxOk 6 ⟨1097, 1105, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_50 :
    sms1_00_evBoxOk 6 ⟨1105, 1109, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_51 :
    sms1_00_evBoxOk 6 ⟨1109, 1113, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_52 :
    sms1_00_evBoxOk 6 ⟨1113, 1117, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_53 :
    sms1_00_evBoxOk 6 ⟨1117, 1121, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_54 :
    sms1_00_evBoxOk 6 ⟨1121, 1125, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_55 :
    sms1_00_evBoxOk 6 ⟨1125, 1129, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_56 :
    sms1_00_evBoxOk 6 ⟨1129, 1133, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_57 :
    sms1_00_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_58 :
    sms1_00_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_59 :
    sms1_00_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_60 :
    sms1_00_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_61 :
    sms1_00_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_62 :
    sms1_00_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_63 :
    sms1_00_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_64 :
    sms1_00_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_65 :
    sms1_00_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_66 :
    sms1_00_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_67 :
    sms1_00_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_68 :
    sms1_00_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_69 :
    sms1_00_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_70 :
    sms1_00_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_71 :
    sms1_00_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_72 :
    sms1_00_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_73 :
    sms1_00_evBoxOk 6 ⟨1197, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_74 :
    sms1_00_evBoxOk 6 ⟨1201, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_75 :
    sms1_00_evBoxOk 6 ⟨1205, 1209, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_76 :
    sms1_00_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_77 :
    sms1_00_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_78 :
    sms1_00_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_79 :
    sms1_00_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_80 :
    sms1_00_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_81 :
    sms1_00_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_82 :
    sms1_00_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_83 :
    sms1_00_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_84 :
    sms1_00_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_85 :
    sms1_00_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_86 :
    sms1_00_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_87 :
    sms1_00_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_88 :
    sms1_00_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_89 :
    sms1_00_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_90 :
    sms1_00_evBoxOk 6 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_91 :
    sms1_00_evBoxOk 6 ⟨1239, 1241, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_92 :
    sms1_00_evBoxOk 6 ⟨1241, 1243, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_93 :
    sms1_00_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_94 :
    sms1_00_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_95 :
    sms1_00_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_96 :
    sms1_00_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_97 :
    sms1_00_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_98 :
    sms1_00_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_99 :
    sms1_00_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_100 :
    sms1_00_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_101 :
    sms1_00_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_102 :
    sms1_00_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_103 :
    sms1_00_evBoxOk 6 ⟨1253, 1255, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_104 :
    sms1_00_evBoxOk 6 ⟨1255, 1257, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_105 :
    sms1_00_evBoxOk 6 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_106 :
    sms1_00_evBoxOk 6 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_107 :
    sms1_00_evBoxOk 6 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_108 :
    sms1_00_evBoxOk 6 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_109 :
    sms1_00_evBoxOk 6 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_110 :
    sms1_00_evBoxOk 6 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_111 :
    sms1_00_evBoxOk 6 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_112 :
    sms1_00_evBoxOk 6 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_113 :
    sms1_00_evBoxOk 6 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_114 :
    sms1_00_evBoxOk 6 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_115 :
    sms1_00_evBoxOk 6 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_116 :
    sms1_00_evBoxOk 6 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_117 :
    sms1_00_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_118 :
    sms1_00_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_119 :
    sms1_00_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_120 :
    sms1_00_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_121 :
    sms1_00_evBoxOk 6 ⟨1289, 1293, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_122 :
    sms1_00_evBoxOk 6 ⟨1293, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_123 :
    sms1_00_evBoxOk 6 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_124 :
    sms1_00_evBoxOk 6 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_125 :
    sms1_00_evBoxOk 6 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_126 :
    sms1_00_evBoxOk 6 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_127 :
    sms1_00_evBoxOk 6 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_128 :
    sms1_00_evBoxOk 6 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_129 :
    sms1_00_evBoxOk 6 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_130 :
    sms1_00_evBoxOk 6 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_131 :
    sms1_00_evBoxOk 6 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_132 :
    sms1_00_evBoxOk 6 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_133 :
    sms1_00_evBoxOk 6 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_134 :
    sms1_00_evBoxOk 6 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_135 :
    sms1_00_evBoxOk 6 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_136 :
    sms1_00_evBoxOk 6 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_137 :
    sms1_00_evBoxOk 6 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_138 :
    sms1_00_evBoxOk 6 ⟨1357, 1361, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_139 :
    sms1_00_evBoxOk 6 ⟨1361, 1365, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_140 :
    sms1_00_evBoxOk 6 ⟨1365, 1369, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_141 :
    sms1_00_evBoxOk 6 ⟨1369, 1373, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_142 :
    sms1_00_evBoxOk 6 ⟨1373, 1377, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_143 :
    sms1_00_evBoxOk 6 ⟨1377, 1381, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_144 :
    sms1_00_evBoxOk 6 ⟨1381, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_145 :
    sms1_00_evBoxOk 6 ⟨1389, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_146 :
    sms1_00_evBoxOk 6 ⟨1397, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_147 :
    sms1_00_evBoxOk 6 ⟨1405, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_148 :
    sms1_00_evBoxOk 6 ⟨1413, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_149 :
    sms1_00_evBoxOk 6 ⟨1421, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_150 :
    sms1_00_evBoxOk 6 ⟨1429, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_151 :
    sms1_00_evBoxOk 6 ⟨1437, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_152 :
    sms1_00_evBoxOk 6 ⟨1445, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_153 :
    sms1_00_evBoxOk 6 ⟨1453, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_154 :
    sms1_00_evBoxOk 6 ⟨1461, 1469, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_155 :
    sms1_00_evBoxOk 6 ⟨1469, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_156 :
    sms1_00_evBoxOk 6 ⟨1477, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_157 :
    sms1_00_evBoxOk 6 ⟨1485, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_158 :
    sms1_00_evBoxOk 6 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_159 :
    sms1_00_evBoxOk 6 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_160 :
    sms1_00_evBoxOk 6 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_161 :
    sms1_00_evBoxOk 6 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_162 :
    sms1_00_evBoxOk 6 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_163 :
    sms1_00_evBoxOk 6 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_164 :
    sms1_00_evBoxOk 6 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_165 :
    sms1_00_evBoxOk 6 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_166 :
    sms1_00_evBoxOk 6 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_167 :
    sms1_00_evBoxOk 6 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_168 :
    sms1_00_evBoxOk 6 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_169 :
    sms1_00_evBoxOk 6 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_170 :
    sms1_00_evBoxOk 6 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_171 :
    sms1_00_evBoxOk 6 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_172 :
    sms1_00_evBoxOk 6 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_173 :
    sms1_00_evBoxOk 6 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_174 :
    sms1_00_evBoxOk 6 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_175 :
    sms1_00_evBoxOk 6 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_176 :
    sms1_00_evBoxOk 6 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_177 :
    sms1_00_evBoxOk 6 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_178 :
    sms1_00_evBoxOk 6 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_179 :
    sms1_00_evBoxOk 6 ⟨1661, 1669, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_180 :
    sms1_00_evBoxOk 6 ⟨1669, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_181 :
    sms1_00_evBoxOk 6 ⟨1677, 1685, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_182 :
    sms1_00_evBoxOk 6 ⟨1685, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_183 :
    sms1_00_evBoxOk 6 ⟨1693, 1701, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_184 :
    sms1_00_evBoxOk 6 ⟨1701, 1717, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_185 :
    sms1_00_evBoxOk 6 ⟨1717, 1733, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_186 :
    sms1_00_evBoxOk 6 ⟨1733, 1749, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_187 :
    sms1_00_evBoxOk 6 ⟨1749, 1765, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_188 :
    sms1_00_evBoxOk 6 ⟨1765, 1781, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_189 :
    sms1_00_evBoxOk 6 ⟨1781, 1797, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_190 :
    sms1_00_evBoxOk 6 ⟨1797, 1813, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_191 :
    sms1_00_evBoxOk 6 ⟨1813, 1829, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_192 :
    sms1_00_evBoxOk 6 ⟨1829, 1845, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_193 :
    sms1_00_evBoxOk 6 ⟨1845, 1861, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_194 :
    sms1_00_evBoxOk 6 ⟨1861, 1877, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_195 :
    sms1_00_evBoxOk 6 ⟨1877, 1893, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_196 :
    sms1_00_evBoxOk 6 ⟨1893, 1909, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_197 :
    sms1_00_evBoxOk 6 ⟨1909, 1925, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_198 :
    sms1_00_evBoxOk 6 ⟨1925, 1941, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_199 :
    sms1_00_evBoxOk 6 ⟨1941, 1957, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_200 :
    sms1_00_evBoxOk 6 ⟨1957, 1973, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_201 :
    sms1_00_evBoxOk 6 ⟨1973, 1989, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_202 :
    sms1_00_evBoxOk 6 ⟨1989, 2005, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_203 :
    sms1_00_evBoxOk 6 ⟨2005, 2021, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_204 :
    sms1_00_evBoxOk 6 ⟨2021, 2037, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_205 :
    sms1_00_evBoxOk 6 ⟨2037, 2053, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_206 :
    sms1_00_evBoxOk 6 ⟨2053, 2069, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_207 :
    sms1_00_evBoxOk 6 ⟨2069, 2085, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_208 :
    sms1_00_evBoxOk 6 ⟨2085, 2101, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_209 :
    sms1_00_evBoxOk 6 ⟨2101, 2117, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_210 :
    sms1_00_evBoxOk 6 ⟨2117, 2149, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_211 :
    sms1_00_evBoxOk 6 ⟨2149, 2181, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_212 :
    sms1_00_evBoxOk 6 ⟨2181, 2213, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_213 :
    sms1_00_evBoxOk 6 ⟨2213, 2245, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_214 :
    sms1_00_evBoxOk 6 ⟨2245, 2277, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_215 :
    sms1_00_evBoxOk 6 ⟨2277, 2309, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_216 :
    sms1_00_evBoxOk 6 ⟨2309, 2341, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_217 :
    sms1_00_evBoxOk 6 ⟨2341, 2373, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_218 :
    sms1_00_evBoxOk 6 ⟨2373, 2405, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_219 :
    sms1_00_evBoxOk 6 ⟨2405, 2437, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_220 :
    sms1_00_evBoxOk 6 ⟨2437, 2469, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_221 :
    sms1_00_evBoxOk 6 ⟨2469, 2501, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_222 :
    sms1_00_evBoxOk 6 ⟨2501, 2533, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_223 :
    sms1_00_evBoxOk 6 ⟨2533, 2565, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_224 :
    sms1_00_evBoxOk 6 ⟨2565, 2597, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_225 :
    sms1_00_evBoxOk 6 ⟨2597, 2629, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_226 :
    sms1_00_evBoxOk 6 ⟨2629, 2661, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_227 :
    sms1_00_evBoxOk 6 ⟨2661, 2693, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_228 :
    sms1_00_evBoxOk 6 ⟨2693, 2725, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_229 :
    sms1_00_evBoxOk 6 ⟨2725, 2757, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_230 :
    sms1_00_evBoxOk 6 ⟨2757, 2821, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_231 :
    sms1_00_evBoxOk 6 ⟨2821, 2885, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_232 :
    sms1_00_evBoxOk 6 ⟨2885, 2949, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_233 :
    sms1_00_evBoxOk 6 ⟨2949, 3013, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_234 :
    sms1_00_evBoxOk 6 ⟨3013, 3077, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_235 :
    sms1_00_evBoxOk 6 ⟨3077, 3141, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_236 :
    sms1_00_evBoxOk 6 ⟨3141, 3205, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_237 :
    sms1_00_evBoxOk 6 ⟨3205, 3269, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_238 :
    sms1_00_evBoxOk 6 ⟨3269, 3333, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_239 :
    sms1_00_evBoxOk 6 ⟨3333, 3397, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_240 :
    sms1_00_evBoxOk 6 ⟨3397, 3461, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_241 :
    sms1_00_evBoxOk 6 ⟨3461, 3525, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_242 :
    sms1_00_evBoxOk 6 ⟨3525, 3589, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_243 :
    sms1_00_evBoxOk 6 ⟨3589, 3653, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_244 :
    sms1_00_evBoxOk 6 ⟨3653, 3717, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_245 :
    sms1_00_evBoxOk 6 ⟨3717, 3781, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_246 :
    sms1_00_evBoxOk 6 ⟨3781, 3845, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_247 :
    sms1_00_evBoxOk 6 ⟨3845, 3909, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_248 :
    sms1_00_evBoxOk 6 ⟨3909, 3973, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_249 :
    sms1_00_evBoxOk 6 ⟨3973, 4101, 128, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_250 :
    sms1_00_evBoxOk 6 ⟨4101, 4229, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_251 :
    sms1_00_evBoxOk 6 ⟨4229, 4357, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_252 :
    sms1_00_evBoxOk 6 ⟨4357, 4485, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_253 :
    sms1_00_evBoxOk 6 ⟨4485, 4613, 128, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_254 :
    sms1_00_evBoxOk 6 ⟨4613, 4741, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_255 :
    sms1_00_evBoxOk 6 ⟨4741, 4869, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_256 :
    sms1_00_evBoxOk 6 ⟨4869, 4997, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_257 :
    sms1_00_evBoxOk 6 ⟨4997, 5125, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_258 :
    sms1_00_evBoxOk 6 ⟨5125, 5253, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_259 :
    sms1_00_evBoxOk 6 ⟨5253, 5381, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_260 :
    sms1_00_evBoxOk 6 ⟨5381, 5509, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_261 :
    sms1_00_evBoxOk 6 ⟨5509, 5637, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_262 :
    sms1_00_evBoxOk 6 ⟨5637, 5765, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_263 :
    sms1_00_evBoxOk 6 ⟨5765, 5893, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_264 :
    sms1_00_evBoxOk 6 ⟨11786, 12037, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_265 :
    sms1_00_evBoxOk 6 ⟨12037, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms1_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      1145 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      7 1 (sms1_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_59 <|
  hr
private theorem sms1_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      1287 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      1145 128 (sms1_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_119 <|
  hr
private theorem sms1_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      1669 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      1287 128 (sms1_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_179 <|
  hr
private theorem sms1_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      3397 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      1669 128 (sms1_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_239 <|
  hr
private theorem sms1_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      3397 128 sms1_00_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms1_00_ev6_265 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms1_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms1_00_m11 sms1_00_m12 sms1_00_m22
      sms1_00_m11Col sms1_00_m12Col sms1_00_m22Col
      sms1_00_hsI sms1_00_hσI sms1_00_heI
      6 48 1
      7 1 sms1_00_ev6_boxes = true :=
  sms1_00_ev6_ok_s0 <|
  sms1_00_ev6_ok_s1 <|
  sms1_00_ev6_ok_s2 <|
  sms1_00_ev6_ok_s3 <|
  sms1_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
