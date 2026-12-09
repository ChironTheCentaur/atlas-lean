/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A02Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.377833,1.37925]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5a_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a_02_ev6_0 :
    b5a_02_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_1 :
    b5a_02_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_2 :
    b5a_02_evBoxOk 6 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_3 :
    b5a_02_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_4 :
    b5a_02_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_5 :
    b5a_02_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_6 :
    b5a_02_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_7 :
    b5a_02_evBoxOk 6 ⟨909, 913, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_8 :
    b5a_02_evBoxOk 6 ⟨913, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_9 :
    b5a_02_evBoxOk 6 ⟨917, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_10 :
    b5a_02_evBoxOk 6 ⟨921, 925, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_11 :
    b5a_02_evBoxOk 6 ⟨925, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_12 :
    b5a_02_evBoxOk 6 ⟨929, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_13 :
    b5a_02_evBoxOk 6 ⟨933, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_14 :
    b5a_02_evBoxOk 6 ⟨937, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_15 :
    b5a_02_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_16 :
    b5a_02_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_17 :
    b5a_02_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_18 :
    b5a_02_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_19 :
    b5a_02_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_20 :
    b5a_02_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_21 :
    b5a_02_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_22 :
    b5a_02_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_23 :
    b5a_02_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_24 :
    b5a_02_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_25 :
    b5a_02_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_26 :
    b5a_02_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_27 :
    b5a_02_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_28 :
    b5a_02_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_29 :
    b5a_02_evBoxOk 6 ⟨997, 1001, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_30 :
    b5a_02_evBoxOk 6 ⟨1001, 1005, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_31 :
    b5a_02_evBoxOk 6 ⟨1005, 1009, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_32 :
    b5a_02_evBoxOk 6 ⟨1009, 1013, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_33 :
    b5a_02_evBoxOk 6 ⟨1013, 1017, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_34 :
    b5a_02_evBoxOk 6 ⟨1017, 1021, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_35 :
    b5a_02_evBoxOk 6 ⟨1021, 1025, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_36 :
    b5a_02_evBoxOk 6 ⟨1025, 1029, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_37 :
    b5a_02_evBoxOk 6 ⟨1029, 1033, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_38 :
    b5a_02_evBoxOk 6 ⟨1033, 1037, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_39 :
    b5a_02_evBoxOk 6 ⟨1037, 1041, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_40 :
    b5a_02_evBoxOk 6 ⟨1041, 1045, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_41 :
    b5a_02_evBoxOk 6 ⟨1045, 1049, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_42 :
    b5a_02_evBoxOk 6 ⟨1049, 1053, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_43 :
    b5a_02_evBoxOk 6 ⟨1053, 1057, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_44 :
    b5a_02_evBoxOk 6 ⟨1057, 1061, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_45 :
    b5a_02_evBoxOk 6 ⟨1061, 1065, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_46 :
    b5a_02_evBoxOk 6 ⟨1065, 1069, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_47 :
    b5a_02_evBoxOk 6 ⟨1069, 1073, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_48 :
    b5a_02_evBoxOk 6 ⟨1073, 1077, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_49 :
    b5a_02_evBoxOk 6 ⟨1077, 1081, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_50 :
    b5a_02_evBoxOk 6 ⟨1081, 1085, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_51 :
    b5a_02_evBoxOk 6 ⟨1085, 1089, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_52 :
    b5a_02_evBoxOk 6 ⟨1089, 1093, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_53 :
    b5a_02_evBoxOk 6 ⟨1093, 1097, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_54 :
    b5a_02_evBoxOk 6 ⟨1097, 1101, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_55 :
    b5a_02_evBoxOk 6 ⟨1101, 1105, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_56 :
    b5a_02_evBoxOk 6 ⟨1105, 1109, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_57 :
    b5a_02_evBoxOk 6 ⟨1109, 1113, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_58 :
    b5a_02_evBoxOk 6 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_59 :
    b5a_02_evBoxOk 6 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_60 :
    b5a_02_evBoxOk 6 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_61 :
    b5a_02_evBoxOk 6 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_62 :
    b5a_02_evBoxOk 6 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_63 :
    b5a_02_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_64 :
    b5a_02_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_65 :
    b5a_02_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_66 :
    b5a_02_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_67 :
    b5a_02_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_68 :
    b5a_02_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_69 :
    b5a_02_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_70 :
    b5a_02_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_71 :
    b5a_02_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_72 :
    b5a_02_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_73 :
    b5a_02_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_74 :
    b5a_02_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_75 :
    b5a_02_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_76 :
    b5a_02_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_77 :
    b5a_02_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_78 :
    b5a_02_evBoxOk 6 ⟨1193, 1197, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_79 :
    b5a_02_evBoxOk 6 ⟨1197, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_80 :
    b5a_02_evBoxOk 6 ⟨1201, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_81 :
    b5a_02_evBoxOk 6 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_82 :
    b5a_02_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_83 :
    b5a_02_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_84 :
    b5a_02_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_85 :
    b5a_02_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_86 :
    b5a_02_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_87 :
    b5a_02_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_88 :
    b5a_02_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_89 :
    b5a_02_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_90 :
    b5a_02_evBoxOk 6 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_91 :
    b5a_02_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_92 :
    b5a_02_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_93 :
    b5a_02_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_94 :
    b5a_02_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_95 :
    b5a_02_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_96 :
    b5a_02_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_97 :
    b5a_02_evBoxOk 6 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_98 :
    b5a_02_evBoxOk 6 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_99 :
    b5a_02_evBoxOk 6 ⟨1241, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_100 :
    b5a_02_evBoxOk 6 ⟨1243, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_101 :
    b5a_02_evBoxOk 6 ⟨1245, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_102 :
    b5a_02_evBoxOk 6 ⟨1247, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_103 :
    b5a_02_evBoxOk 6 ⟨1249, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_104 :
    b5a_02_evBoxOk 6 ⟨1251, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_105 :
    b5a_02_evBoxOk 6 ⟨1253, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_106 :
    b5a_02_evBoxOk 6 ⟨1255, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_107 :
    b5a_02_evBoxOk 6 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_108 :
    b5a_02_evBoxOk 6 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_109 :
    b5a_02_evBoxOk 6 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_110 :
    b5a_02_evBoxOk 6 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_111 :
    b5a_02_evBoxOk 6 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_112 :
    b5a_02_evBoxOk 6 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_113 :
    b5a_02_evBoxOk 6 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_114 :
    b5a_02_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_115 :
    b5a_02_evBoxOk 6 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_116 :
    b5a_02_evBoxOk 6 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_117 :
    b5a_02_evBoxOk 6 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_118 :
    b5a_02_evBoxOk 6 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_119 :
    b5a_02_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_120 :
    b5a_02_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_121 :
    b5a_02_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_122 :
    b5a_02_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_123 :
    b5a_02_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_124 :
    b5a_02_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_125 :
    b5a_02_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_126 :
    b5a_02_evBoxOk 6 ⟨1295, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_127 :
    b5a_02_evBoxOk 6 ⟨1299, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_128 :
    b5a_02_evBoxOk 6 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_129 :
    b5a_02_evBoxOk 6 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_130 :
    b5a_02_evBoxOk 6 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_131 :
    b5a_02_evBoxOk 6 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_132 :
    b5a_02_evBoxOk 6 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_133 :
    b5a_02_evBoxOk 6 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_134 :
    b5a_02_evBoxOk 6 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_135 :
    b5a_02_evBoxOk 6 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_136 :
    b5a_02_evBoxOk 6 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_137 :
    b5a_02_evBoxOk 6 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_138 :
    b5a_02_evBoxOk 6 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_139 :
    b5a_02_evBoxOk 6 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_140 :
    b5a_02_evBoxOk 6 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_141 :
    b5a_02_evBoxOk 6 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_142 :
    b5a_02_evBoxOk 6 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_143 :
    b5a_02_evBoxOk 6 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_144 :
    b5a_02_evBoxOk 6 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_145 :
    b5a_02_evBoxOk 6 ⟨1371, 1375, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_146 :
    b5a_02_evBoxOk 6 ⟨1375, 1379, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_147 :
    b5a_02_evBoxOk 6 ⟨1379, 1383, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_148 :
    b5a_02_evBoxOk 6 ⟨1383, 1387, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_149 :
    b5a_02_evBoxOk 6 ⟨1387, 1391, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_150 :
    b5a_02_evBoxOk 6 ⟨1391, 1395, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_151 :
    b5a_02_evBoxOk 6 ⟨1395, 1403, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_152 :
    b5a_02_evBoxOk 6 ⟨1403, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_153 :
    b5a_02_evBoxOk 6 ⟨1411, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_154 :
    b5a_02_evBoxOk 6 ⟨1419, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_155 :
    b5a_02_evBoxOk 6 ⟨1427, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_156 :
    b5a_02_evBoxOk 6 ⟨1435, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_157 :
    b5a_02_evBoxOk 6 ⟨1443, 1451, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_158 :
    b5a_02_evBoxOk 6 ⟨1451, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_159 :
    b5a_02_evBoxOk 6 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_160 :
    b5a_02_evBoxOk 6 ⟨1467, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_161 :
    b5a_02_evBoxOk 6 ⟨1475, 1483, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_162 :
    b5a_02_evBoxOk 6 ⟨1483, 1491, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_163 :
    b5a_02_evBoxOk 6 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_164 :
    b5a_02_evBoxOk 6 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_165 :
    b5a_02_evBoxOk 6 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_166 :
    b5a_02_evBoxOk 6 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_167 :
    b5a_02_evBoxOk 6 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_168 :
    b5a_02_evBoxOk 6 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_169 :
    b5a_02_evBoxOk 6 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_170 :
    b5a_02_evBoxOk 6 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_171 :
    b5a_02_evBoxOk 6 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_172 :
    b5a_02_evBoxOk 6 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_173 :
    b5a_02_evBoxOk 6 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_174 :
    b5a_02_evBoxOk 6 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_175 :
    b5a_02_evBoxOk 6 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_176 :
    b5a_02_evBoxOk 6 ⟨1595, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_177 :
    b5a_02_evBoxOk 6 ⟨1603, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_178 :
    b5a_02_evBoxOk 6 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_179 :
    b5a_02_evBoxOk 6 ⟨1619, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_180 :
    b5a_02_evBoxOk 6 ⟨1627, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_181 :
    b5a_02_evBoxOk 6 ⟨1635, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_182 :
    b5a_02_evBoxOk 6 ⟨1643, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_183 :
    b5a_02_evBoxOk 6 ⟨1651, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_184 :
    b5a_02_evBoxOk 6 ⟨1659, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_185 :
    b5a_02_evBoxOk 6 ⟨1667, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_186 :
    b5a_02_evBoxOk 6 ⟨1675, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_187 :
    b5a_02_evBoxOk 6 ⟨1683, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_188 :
    b5a_02_evBoxOk 6 ⟨1691, 1699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_189 :
    b5a_02_evBoxOk 6 ⟨1699, 1707, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_190 :
    b5a_02_evBoxOk 6 ⟨1707, 1715, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_191 :
    b5a_02_evBoxOk 6 ⟨1715, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_192 :
    b5a_02_evBoxOk 6 ⟨1723, 1731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_193 :
    b5a_02_evBoxOk 6 ⟨1731, 1747, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_194 :
    b5a_02_evBoxOk 6 ⟨1747, 1763, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_195 :
    b5a_02_evBoxOk 6 ⟨1763, 1779, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_196 :
    b5a_02_evBoxOk 6 ⟨1779, 1795, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_197 :
    b5a_02_evBoxOk 6 ⟨1795, 1811, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_198 :
    b5a_02_evBoxOk 6 ⟨1811, 1827, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_199 :
    b5a_02_evBoxOk 6 ⟨1827, 1843, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_200 :
    b5a_02_evBoxOk 6 ⟨1843, 1859, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_201 :
    b5a_02_evBoxOk 6 ⟨1859, 1875, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_202 :
    b5a_02_evBoxOk 6 ⟨1875, 1891, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_203 :
    b5a_02_evBoxOk 6 ⟨1891, 1907, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_204 :
    b5a_02_evBoxOk 6 ⟨1907, 1923, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_205 :
    b5a_02_evBoxOk 6 ⟨1923, 1939, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_206 :
    b5a_02_evBoxOk 6 ⟨1939, 1955, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_207 :
    b5a_02_evBoxOk 6 ⟨1955, 1971, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_208 :
    b5a_02_evBoxOk 6 ⟨1971, 1987, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_209 :
    b5a_02_evBoxOk 6 ⟨1987, 2003, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_210 :
    b5a_02_evBoxOk 6 ⟨2003, 2019, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_211 :
    b5a_02_evBoxOk 6 ⟨2019, 2035, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_212 :
    b5a_02_evBoxOk 6 ⟨2035, 2051, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_213 :
    b5a_02_evBoxOk 6 ⟨2051, 2067, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_214 :
    b5a_02_evBoxOk 6 ⟨2067, 2083, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_215 :
    b5a_02_evBoxOk 6 ⟨2083, 2099, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_216 :
    b5a_02_evBoxOk 6 ⟨2099, 2115, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_217 :
    b5a_02_evBoxOk 6 ⟨2115, 2131, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_218 :
    b5a_02_evBoxOk 6 ⟨2131, 2147, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_219 :
    b5a_02_evBoxOk 6 ⟨2147, 2163, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_220 :
    b5a_02_evBoxOk 6 ⟨2163, 2179, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_221 :
    b5a_02_evBoxOk 6 ⟨2179, 2211, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_222 :
    b5a_02_evBoxOk 6 ⟨2211, 2243, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_223 :
    b5a_02_evBoxOk 6 ⟨2243, 2275, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_224 :
    b5a_02_evBoxOk 6 ⟨2275, 2307, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_225 :
    b5a_02_evBoxOk 6 ⟨2307, 2339, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_226 :
    b5a_02_evBoxOk 6 ⟨2339, 2371, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_227 :
    b5a_02_evBoxOk 6 ⟨2371, 2403, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_228 :
    b5a_02_evBoxOk 6 ⟨2403, 2435, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_229 :
    b5a_02_evBoxOk 6 ⟨2435, 2467, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_230 :
    b5a_02_evBoxOk 6 ⟨2467, 2499, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_231 :
    b5a_02_evBoxOk 6 ⟨2499, 2531, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_232 :
    b5a_02_evBoxOk 6 ⟨2531, 2563, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_233 :
    b5a_02_evBoxOk 6 ⟨2563, 2595, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_234 :
    b5a_02_evBoxOk 6 ⟨2595, 2627, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_235 :
    b5a_02_evBoxOk 6 ⟨2627, 2659, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_236 :
    b5a_02_evBoxOk 6 ⟨2659, 2691, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_237 :
    b5a_02_evBoxOk 6 ⟨2691, 2723, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_238 :
    b5a_02_evBoxOk 6 ⟨2723, 2755, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_239 :
    b5a_02_evBoxOk 6 ⟨2755, 2787, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_240 :
    b5a_02_evBoxOk 6 ⟨2787, 2819, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_241 :
    b5a_02_evBoxOk 6 ⟨2819, 2851, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_242 :
    b5a_02_evBoxOk 6 ⟨2851, 2915, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_243 :
    b5a_02_evBoxOk 6 ⟨2915, 2979, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_244 :
    b5a_02_evBoxOk 6 ⟨2979, 3043, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_245 :
    b5a_02_evBoxOk 6 ⟨3043, 3107, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_246 :
    b5a_02_evBoxOk 6 ⟨3107, 3171, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_247 :
    b5a_02_evBoxOk 6 ⟨3171, 3235, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_248 :
    b5a_02_evBoxOk 6 ⟨3235, 3299, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_249 :
    b5a_02_evBoxOk 6 ⟨3299, 3363, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_250 :
    b5a_02_evBoxOk 6 ⟨3363, 3427, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_251 :
    b5a_02_evBoxOk 6 ⟨3427, 3491, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_252 :
    b5a_02_evBoxOk 6 ⟨3491, 3555, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_253 :
    b5a_02_evBoxOk 6 ⟨3555, 3619, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_254 :
    b5a_02_evBoxOk 6 ⟨3619, 3683, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_255 :
    b5a_02_evBoxOk 6 ⟨3683, 3747, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_256 :
    b5a_02_evBoxOk 6 ⟨3747, 3811, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_257 :
    b5a_02_evBoxOk 6 ⟨3811, 3875, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_258 :
    b5a_02_evBoxOk 6 ⟨3875, 3939, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_259 :
    b5a_02_evBoxOk 6 ⟨3939, 4003, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_260 :
    b5a_02_evBoxOk 6 ⟨4003, 4067, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_261 :
    b5a_02_evBoxOk 6 ⟨4067, 4131, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_262 :
    b5a_02_evBoxOk 6 ⟨4131, 4259, 128, 8, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_263 :
    b5a_02_evBoxOk 6 ⟨4259, 4387, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_264 :
    b5a_02_evBoxOk 6 ⟨4387, 4515, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_265 :
    b5a_02_evBoxOk 6 ⟨4515, 4643, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_266 :
    b5a_02_evBoxOk 6 ⟨4643, 4771, 128, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_267 :
    b5a_02_evBoxOk 6 ⟨4771, 4899, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_268 :
    b5a_02_evBoxOk 6 ⟨4899, 5027, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_269 :
    b5a_02_evBoxOk 6 ⟨5027, 5155, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_270 :
    b5a_02_evBoxOk 6 ⟨5155, 5283, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_271 :
    b5a_02_evBoxOk 6 ⟨5283, 5411, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_272 :
    b5a_02_evBoxOk 6 ⟨5411, 5539, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_273 :
    b5a_02_evBoxOk 6 ⟨5539, 5667, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_274 :
    b5a_02_evBoxOk 6 ⟨5667, 5795, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_275 :
    b5a_02_evBoxOk 6 ⟨5795, 5923, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_276 :
    b5a_02_evBoxOk 6 ⟨11846, 12067, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_277 :
    b5a_02_evBoxOk 6 ⟨12067, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5a_02_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      1121 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      7 1 (b5a_02_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_59 <|
  hr
private theorem b5a_02_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      1283 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      1121 128 (b5a_02_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_119 <|
  hr
private theorem b5a_02_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      1627 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      1283 128 (b5a_02_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_179 <|
  hr
private theorem b5a_02_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      2787 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      1627 128 (b5a_02_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_239 <|
  hr
private theorem b5a_02_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      2787 128 b5a_02_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_02_ev6_277 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5a_02_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_02_m11 b5a_02_m12 b5a_02_m22
      b5a_02_m11Col b5a_02_m12Col b5a_02_m22Col
      b5a_02_hsI b5a_02_hσI b5a_02_heI
      6 48 1
      7 1 b5a_02_ev6_boxes = true :=
  b5a_02_ev6_ok_s0 <|
  b5a_02_ev6_ok_s1 <|
  b5a_02_ev6_ok_s2 <|
  b5a_02_ev6_ok_s3 <|
  b5a_02_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
