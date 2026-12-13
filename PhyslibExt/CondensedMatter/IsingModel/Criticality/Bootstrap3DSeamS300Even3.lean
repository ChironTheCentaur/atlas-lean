/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS300Core

/-!
# Mixed Even Chunk 3 for `[0.515,0.5155]x[1.364688,1.36625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `sms3_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms3_00_ev6_0 :
    sms3_00_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_1 :
    sms3_00_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_2 :
    sms3_00_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_3 :
    sms3_00_evBoxOk 6 ⟨901, 905, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_4 :
    sms3_00_evBoxOk 6 ⟨905, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_5 :
    sms3_00_evBoxOk 6 ⟨909, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_6 :
    sms3_00_evBoxOk 6 ⟨913, 917, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_7 :
    sms3_00_evBoxOk 6 ⟨917, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_8 :
    sms3_00_evBoxOk 6 ⟨921, 925, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_9 :
    sms3_00_evBoxOk 6 ⟨925, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_10 :
    sms3_00_evBoxOk 6 ⟨929, 933, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_11 :
    sms3_00_evBoxOk 6 ⟨933, 937, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_12 :
    sms3_00_evBoxOk 6 ⟨937, 941, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_13 :
    sms3_00_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_14 :
    sms3_00_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_15 :
    sms3_00_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_16 :
    sms3_00_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_17 :
    sms3_00_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_18 :
    sms3_00_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_19 :
    sms3_00_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_20 :
    sms3_00_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_21 :
    sms3_00_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_22 :
    sms3_00_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_23 :
    sms3_00_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_24 :
    sms3_00_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_25 :
    sms3_00_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_26 :
    sms3_00_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_27 :
    sms3_00_evBoxOk 6 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_28 :
    sms3_00_evBoxOk 6 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_29 :
    sms3_00_evBoxOk 6 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_30 :
    sms3_00_evBoxOk 6 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_31 :
    sms3_00_evBoxOk 6 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_32 :
    sms3_00_evBoxOk 6 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_33 :
    sms3_00_evBoxOk 6 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_34 :
    sms3_00_evBoxOk 6 ⟨1025, 1029, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_35 :
    sms3_00_evBoxOk 6 ⟨1029, 1033, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_36 :
    sms3_00_evBoxOk 6 ⟨1033, 1037, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_37 :
    sms3_00_evBoxOk 6 ⟨1037, 1041, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_38 :
    sms3_00_evBoxOk 6 ⟨1041, 1045, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_39 :
    sms3_00_evBoxOk 6 ⟨1045, 1049, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_40 :
    sms3_00_evBoxOk 6 ⟨1049, 1053, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_41 :
    sms3_00_evBoxOk 6 ⟨1053, 1057, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_42 :
    sms3_00_evBoxOk 6 ⟨1057, 1061, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_43 :
    sms3_00_evBoxOk 6 ⟨1061, 1065, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_44 :
    sms3_00_evBoxOk 6 ⟨1065, 1069, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_45 :
    sms3_00_evBoxOk 6 ⟨1069, 1073, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_46 :
    sms3_00_evBoxOk 6 ⟨1073, 1081, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_47 :
    sms3_00_evBoxOk 6 ⟨1081, 1089, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_48 :
    sms3_00_evBoxOk 6 ⟨1089, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_49 :
    sms3_00_evBoxOk 6 ⟨1097, 1105, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_50 :
    sms3_00_evBoxOk 6 ⟨1105, 1109, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_51 :
    sms3_00_evBoxOk 6 ⟨1109, 1113, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_52 :
    sms3_00_evBoxOk 6 ⟨1113, 1117, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_53 :
    sms3_00_evBoxOk 6 ⟨1117, 1121, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_54 :
    sms3_00_evBoxOk 6 ⟨1121, 1125, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_55 :
    sms3_00_evBoxOk 6 ⟨1125, 1129, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_56 :
    sms3_00_evBoxOk 6 ⟨1129, 1133, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_57 :
    sms3_00_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_58 :
    sms3_00_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_59 :
    sms3_00_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_60 :
    sms3_00_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_61 :
    sms3_00_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_62 :
    sms3_00_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_63 :
    sms3_00_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_64 :
    sms3_00_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_65 :
    sms3_00_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_66 :
    sms3_00_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_67 :
    sms3_00_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_68 :
    sms3_00_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_69 :
    sms3_00_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_70 :
    sms3_00_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_71 :
    sms3_00_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_72 :
    sms3_00_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_73 :
    sms3_00_evBoxOk 6 ⟨1197, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_74 :
    sms3_00_evBoxOk 6 ⟨1201, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_75 :
    sms3_00_evBoxOk 6 ⟨1205, 1209, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_76 :
    sms3_00_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_77 :
    sms3_00_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_78 :
    sms3_00_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_79 :
    sms3_00_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_80 :
    sms3_00_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_81 :
    sms3_00_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_82 :
    sms3_00_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_83 :
    sms3_00_evBoxOk 6 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_84 :
    sms3_00_evBoxOk 6 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_85 :
    sms3_00_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_86 :
    sms3_00_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_87 :
    sms3_00_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_88 :
    sms3_00_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_89 :
    sms3_00_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_90 :
    sms3_00_evBoxOk 6 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_91 :
    sms3_00_evBoxOk 6 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_92 :
    sms3_00_evBoxOk 6 ⟨1241, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_93 :
    sms3_00_evBoxOk 6 ⟨1243, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_94 :
    sms3_00_evBoxOk 6 ⟨1245, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_95 :
    sms3_00_evBoxOk 6 ⟨1247, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_96 :
    sms3_00_evBoxOk 6 ⟨1249, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_97 :
    sms3_00_evBoxOk 6 ⟨1251, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_98 :
    sms3_00_evBoxOk 6 ⟨1253, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_99 :
    sms3_00_evBoxOk 6 ⟨1255, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_100 :
    sms3_00_evBoxOk 6 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_101 :
    sms3_00_evBoxOk 6 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_102 :
    sms3_00_evBoxOk 6 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_103 :
    sms3_00_evBoxOk 6 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_104 :
    sms3_00_evBoxOk 6 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_105 :
    sms3_00_evBoxOk 6 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_106 :
    sms3_00_evBoxOk 6 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_107 :
    sms3_00_evBoxOk 6 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_108 :
    sms3_00_evBoxOk 6 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_109 :
    sms3_00_evBoxOk 6 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_110 :
    sms3_00_evBoxOk 6 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_111 :
    sms3_00_evBoxOk 6 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_112 :
    sms3_00_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_113 :
    sms3_00_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_114 :
    sms3_00_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_115 :
    sms3_00_evBoxOk 6 ⟨1287, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_116 :
    sms3_00_evBoxOk 6 ⟨1291, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_117 :
    sms3_00_evBoxOk 6 ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_118 :
    sms3_00_evBoxOk 6 ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_119 :
    sms3_00_evBoxOk 6 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_120 :
    sms3_00_evBoxOk 6 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_121 :
    sms3_00_evBoxOk 6 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_122 :
    sms3_00_evBoxOk 6 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_123 :
    sms3_00_evBoxOk 6 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_124 :
    sms3_00_evBoxOk 6 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_125 :
    sms3_00_evBoxOk 6 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_126 :
    sms3_00_evBoxOk 6 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_127 :
    sms3_00_evBoxOk 6 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_128 :
    sms3_00_evBoxOk 6 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_129 :
    sms3_00_evBoxOk 6 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_130 :
    sms3_00_evBoxOk 6 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_131 :
    sms3_00_evBoxOk 6 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_132 :
    sms3_00_evBoxOk 6 ⟨1355, 1359, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_133 :
    sms3_00_evBoxOk 6 ⟨1359, 1363, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_134 :
    sms3_00_evBoxOk 6 ⟨1363, 1367, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_135 :
    sms3_00_evBoxOk 6 ⟨1367, 1371, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_136 :
    sms3_00_evBoxOk 6 ⟨1371, 1375, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_137 :
    sms3_00_evBoxOk 6 ⟨1375, 1379, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_138 :
    sms3_00_evBoxOk 6 ⟨1379, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_139 :
    sms3_00_evBoxOk 6 ⟨1387, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_140 :
    sms3_00_evBoxOk 6 ⟨1395, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_141 :
    sms3_00_evBoxOk 6 ⟨1403, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_142 :
    sms3_00_evBoxOk 6 ⟨1411, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_143 :
    sms3_00_evBoxOk 6 ⟨1419, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_144 :
    sms3_00_evBoxOk 6 ⟨1427, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_145 :
    sms3_00_evBoxOk 6 ⟨1435, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_146 :
    sms3_00_evBoxOk 6 ⟨1443, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_147 :
    sms3_00_evBoxOk 6 ⟨1451, 1459, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_148 :
    sms3_00_evBoxOk 6 ⟨1459, 1467, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_149 :
    sms3_00_evBoxOk 6 ⟨1467, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_150 :
    sms3_00_evBoxOk 6 ⟨1475, 1483, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_151 :
    sms3_00_evBoxOk 6 ⟨1483, 1491, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_152 :
    sms3_00_evBoxOk 6 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_153 :
    sms3_00_evBoxOk 6 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_154 :
    sms3_00_evBoxOk 6 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_155 :
    sms3_00_evBoxOk 6 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_156 :
    sms3_00_evBoxOk 6 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_157 :
    sms3_00_evBoxOk 6 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_158 :
    sms3_00_evBoxOk 6 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_159 :
    sms3_00_evBoxOk 6 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_160 :
    sms3_00_evBoxOk 6 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_161 :
    sms3_00_evBoxOk 6 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_162 :
    sms3_00_evBoxOk 6 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_163 :
    sms3_00_evBoxOk 6 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_164 :
    sms3_00_evBoxOk 6 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_165 :
    sms3_00_evBoxOk 6 ⟨1595, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_166 :
    sms3_00_evBoxOk 6 ⟨1603, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_167 :
    sms3_00_evBoxOk 6 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_168 :
    sms3_00_evBoxOk 6 ⟨1619, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_169 :
    sms3_00_evBoxOk 6 ⟨1627, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_170 :
    sms3_00_evBoxOk 6 ⟨1635, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_171 :
    sms3_00_evBoxOk 6 ⟨1643, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_172 :
    sms3_00_evBoxOk 6 ⟨1651, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_173 :
    sms3_00_evBoxOk 6 ⟨1659, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_174 :
    sms3_00_evBoxOk 6 ⟨1667, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_175 :
    sms3_00_evBoxOk 6 ⟨1675, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_176 :
    sms3_00_evBoxOk 6 ⟨1683, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_177 :
    sms3_00_evBoxOk 6 ⟨1691, 1707, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_178 :
    sms3_00_evBoxOk 6 ⟨1707, 1723, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_179 :
    sms3_00_evBoxOk 6 ⟨1723, 1739, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_180 :
    sms3_00_evBoxOk 6 ⟨1739, 1755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_181 :
    sms3_00_evBoxOk 6 ⟨1755, 1771, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_182 :
    sms3_00_evBoxOk 6 ⟨1771, 1787, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_183 :
    sms3_00_evBoxOk 6 ⟨1787, 1803, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_184 :
    sms3_00_evBoxOk 6 ⟨1803, 1819, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_185 :
    sms3_00_evBoxOk 6 ⟨1819, 1835, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_186 :
    sms3_00_evBoxOk 6 ⟨1835, 1851, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_187 :
    sms3_00_evBoxOk 6 ⟨1851, 1867, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_188 :
    sms3_00_evBoxOk 6 ⟨1867, 1883, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_189 :
    sms3_00_evBoxOk 6 ⟨1883, 1899, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_190 :
    sms3_00_evBoxOk 6 ⟨1899, 1915, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_191 :
    sms3_00_evBoxOk 6 ⟨1915, 1931, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_192 :
    sms3_00_evBoxOk 6 ⟨1931, 1947, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_193 :
    sms3_00_evBoxOk 6 ⟨1947, 1963, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_194 :
    sms3_00_evBoxOk 6 ⟨1963, 1979, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_195 :
    sms3_00_evBoxOk 6 ⟨1979, 1995, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_196 :
    sms3_00_evBoxOk 6 ⟨1995, 2011, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_197 :
    sms3_00_evBoxOk 6 ⟨2011, 2027, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_198 :
    sms3_00_evBoxOk 6 ⟨2027, 2043, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_199 :
    sms3_00_evBoxOk 6 ⟨2043, 2059, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_200 :
    sms3_00_evBoxOk 6 ⟨2059, 2075, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_201 :
    sms3_00_evBoxOk 6 ⟨2075, 2091, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_202 :
    sms3_00_evBoxOk 6 ⟨2091, 2107, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_203 :
    sms3_00_evBoxOk 6 ⟨2107, 2123, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_204 :
    sms3_00_evBoxOk 6 ⟨2123, 2155, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_205 :
    sms3_00_evBoxOk 6 ⟨2155, 2187, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_206 :
    sms3_00_evBoxOk 6 ⟨2187, 2219, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_207 :
    sms3_00_evBoxOk 6 ⟨2219, 2251, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_208 :
    sms3_00_evBoxOk 6 ⟨2251, 2283, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_209 :
    sms3_00_evBoxOk 6 ⟨2283, 2315, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_210 :
    sms3_00_evBoxOk 6 ⟨2315, 2347, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_211 :
    sms3_00_evBoxOk 6 ⟨2347, 2379, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_212 :
    sms3_00_evBoxOk 6 ⟨2379, 2411, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_213 :
    sms3_00_evBoxOk 6 ⟨2411, 2443, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_214 :
    sms3_00_evBoxOk 6 ⟨2443, 2475, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_215 :
    sms3_00_evBoxOk 6 ⟨2475, 2507, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_216 :
    sms3_00_evBoxOk 6 ⟨2507, 2539, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_217 :
    sms3_00_evBoxOk 6 ⟨2539, 2571, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_218 :
    sms3_00_evBoxOk 6 ⟨2571, 2603, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_219 :
    sms3_00_evBoxOk 6 ⟨2603, 2635, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_220 :
    sms3_00_evBoxOk 6 ⟨2635, 2667, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_221 :
    sms3_00_evBoxOk 6 ⟨2667, 2699, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_222 :
    sms3_00_evBoxOk 6 ⟨2699, 2731, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_223 :
    sms3_00_evBoxOk 6 ⟨2731, 2795, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_224 :
    sms3_00_evBoxOk 6 ⟨2795, 2859, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_225 :
    sms3_00_evBoxOk 6 ⟨2859, 2923, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_226 :
    sms3_00_evBoxOk 6 ⟨2923, 2987, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_227 :
    sms3_00_evBoxOk 6 ⟨2987, 3051, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_228 :
    sms3_00_evBoxOk 6 ⟨3051, 3115, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_229 :
    sms3_00_evBoxOk 6 ⟨3115, 3179, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_230 :
    sms3_00_evBoxOk 6 ⟨3179, 3243, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_231 :
    sms3_00_evBoxOk 6 ⟨3243, 3307, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_232 :
    sms3_00_evBoxOk 6 ⟨3307, 3371, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_233 :
    sms3_00_evBoxOk 6 ⟨3371, 3435, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_234 :
    sms3_00_evBoxOk 6 ⟨3435, 3499, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_235 :
    sms3_00_evBoxOk 6 ⟨3499, 3563, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_236 :
    sms3_00_evBoxOk 6 ⟨3563, 3627, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_237 :
    sms3_00_evBoxOk 6 ⟨3627, 3691, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_238 :
    sms3_00_evBoxOk 6 ⟨3691, 3755, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_239 :
    sms3_00_evBoxOk 6 ⟨3755, 3819, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_240 :
    sms3_00_evBoxOk 6 ⟨3819, 3883, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_241 :
    sms3_00_evBoxOk 6 ⟨3883, 3947, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_242 :
    sms3_00_evBoxOk 6 ⟨3947, 4011, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_243 :
    sms3_00_evBoxOk 6 ⟨4011, 4139, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_244 :
    sms3_00_evBoxOk 6 ⟨4139, 4267, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_245 :
    sms3_00_evBoxOk 6 ⟨4267, 4395, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_246 :
    sms3_00_evBoxOk 6 ⟨4395, 4523, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_247 :
    sms3_00_evBoxOk 6 ⟨4523, 4651, 128, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_248 :
    sms3_00_evBoxOk 6 ⟨4651, 4779, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_249 :
    sms3_00_evBoxOk 6 ⟨4779, 4907, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_250 :
    sms3_00_evBoxOk 6 ⟨4907, 5035, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_251 :
    sms3_00_evBoxOk 6 ⟨5035, 5163, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_252 :
    sms3_00_evBoxOk 6 ⟨5163, 5291, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_253 :
    sms3_00_evBoxOk 6 ⟨5291, 5419, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_254 :
    sms3_00_evBoxOk 6 ⟨5419, 5547, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_255 :
    sms3_00_evBoxOk 6 ⟨5547, 5675, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_256 :
    sms3_00_evBoxOk 6 ⟨5675, 5803, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_257 :
    sms3_00_evBoxOk 6 ⟨5803, 5931, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_258 :
    sms3_00_evBoxOk 6 ⟨5931, 6144, 128, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem sms3_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      1145 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      7 1 (sms3_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_59 <|
  hr
private theorem sms3_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      1307 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      1145 128 (sms3_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_119 <|
  hr
private theorem sms3_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      1739 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      1307 128 (sms3_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_179 <|
  hr
private theorem sms3_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      3819 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      1739 128 (sms3_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_239 <|
  hr
private theorem sms3_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      3819 128 sms3_00_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms3_00_ev6_258 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms3_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms3_00_m11 sms3_00_m12 sms3_00_m22
      sms3_00_m11Col sms3_00_m12Col sms3_00_m22Col
      sms3_00_hsI sms3_00_hσI sms3_00_heI
      6 48 1
      7 1 sms3_00_ev6_boxes = true :=
  sms3_00_ev6_ok_s0 <|
  sms3_00_ev6_ok_s1 <|
  sms3_00_ev6_ok_s2 <|
  sms3_00_ev6_ok_s3 <|
  sms3_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
