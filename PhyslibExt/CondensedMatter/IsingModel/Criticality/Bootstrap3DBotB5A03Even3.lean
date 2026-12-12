/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A03Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.37925,1.380667]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5a_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a_03_ev6_0 :
    b5a_03_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_1 :
    b5a_03_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_2 :
    b5a_03_evBoxOk 6 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_3 :
    b5a_03_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_4 :
    b5a_03_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_5 :
    b5a_03_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_6 :
    b5a_03_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_7 :
    b5a_03_evBoxOk 6 ⟨909, 913, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_8 :
    b5a_03_evBoxOk 6 ⟨913, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_9 :
    b5a_03_evBoxOk 6 ⟨917, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_10 :
    b5a_03_evBoxOk 6 ⟨921, 925, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_11 :
    b5a_03_evBoxOk 6 ⟨925, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_12 :
    b5a_03_evBoxOk 6 ⟨929, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_13 :
    b5a_03_evBoxOk 6 ⟨933, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_14 :
    b5a_03_evBoxOk 6 ⟨937, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_15 :
    b5a_03_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_16 :
    b5a_03_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_17 :
    b5a_03_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_18 :
    b5a_03_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_19 :
    b5a_03_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_20 :
    b5a_03_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_21 :
    b5a_03_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_22 :
    b5a_03_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_23 :
    b5a_03_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_24 :
    b5a_03_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_25 :
    b5a_03_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_26 :
    b5a_03_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_27 :
    b5a_03_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_28 :
    b5a_03_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_29 :
    b5a_03_evBoxOk 6 ⟨997, 1001, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_30 :
    b5a_03_evBoxOk 6 ⟨1001, 1005, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_31 :
    b5a_03_evBoxOk 6 ⟨1005, 1009, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_32 :
    b5a_03_evBoxOk 6 ⟨1009, 1013, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_33 :
    b5a_03_evBoxOk 6 ⟨1013, 1017, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_34 :
    b5a_03_evBoxOk 6 ⟨1017, 1021, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_35 :
    b5a_03_evBoxOk 6 ⟨1021, 1025, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_36 :
    b5a_03_evBoxOk 6 ⟨1025, 1029, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_37 :
    b5a_03_evBoxOk 6 ⟨1029, 1033, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_38 :
    b5a_03_evBoxOk 6 ⟨1033, 1037, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_39 :
    b5a_03_evBoxOk 6 ⟨1037, 1041, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_40 :
    b5a_03_evBoxOk 6 ⟨1041, 1045, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_41 :
    b5a_03_evBoxOk 6 ⟨1045, 1049, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_42 :
    b5a_03_evBoxOk 6 ⟨1049, 1053, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_43 :
    b5a_03_evBoxOk 6 ⟨1053, 1057, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_44 :
    b5a_03_evBoxOk 6 ⟨1057, 1061, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_45 :
    b5a_03_evBoxOk 6 ⟨1061, 1065, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_46 :
    b5a_03_evBoxOk 6 ⟨1065, 1069, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_47 :
    b5a_03_evBoxOk 6 ⟨1069, 1073, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_48 :
    b5a_03_evBoxOk 6 ⟨1073, 1077, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_49 :
    b5a_03_evBoxOk 6 ⟨1077, 1081, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_50 :
    b5a_03_evBoxOk 6 ⟨1081, 1085, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_51 :
    b5a_03_evBoxOk 6 ⟨1085, 1089, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_52 :
    b5a_03_evBoxOk 6 ⟨1089, 1093, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_53 :
    b5a_03_evBoxOk 6 ⟨1093, 1097, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_54 :
    b5a_03_evBoxOk 6 ⟨1097, 1101, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_55 :
    b5a_03_evBoxOk 6 ⟨1101, 1105, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_56 :
    b5a_03_evBoxOk 6 ⟨1105, 1109, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_57 :
    b5a_03_evBoxOk 6 ⟨1109, 1113, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_58 :
    b5a_03_evBoxOk 6 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_59 :
    b5a_03_evBoxOk 6 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_60 :
    b5a_03_evBoxOk 6 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_61 :
    b5a_03_evBoxOk 6 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_62 :
    b5a_03_evBoxOk 6 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_63 :
    b5a_03_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_64 :
    b5a_03_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_65 :
    b5a_03_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_66 :
    b5a_03_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_67 :
    b5a_03_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_68 :
    b5a_03_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_69 :
    b5a_03_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_70 :
    b5a_03_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_71 :
    b5a_03_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_72 :
    b5a_03_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_73 :
    b5a_03_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_74 :
    b5a_03_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_75 :
    b5a_03_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_76 :
    b5a_03_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_77 :
    b5a_03_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_78 :
    b5a_03_evBoxOk 6 ⟨1193, 1197, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_79 :
    b5a_03_evBoxOk 6 ⟨1197, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_80 :
    b5a_03_evBoxOk 6 ⟨1201, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_81 :
    b5a_03_evBoxOk 6 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_82 :
    b5a_03_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_83 :
    b5a_03_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_84 :
    b5a_03_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_85 :
    b5a_03_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_86 :
    b5a_03_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_87 :
    b5a_03_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_88 :
    b5a_03_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_89 :
    b5a_03_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_90 :
    b5a_03_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_91 :
    b5a_03_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_92 :
    b5a_03_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_93 :
    b5a_03_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_94 :
    b5a_03_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_95 :
    b5a_03_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_96 :
    b5a_03_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_97 :
    b5a_03_evBoxOk 6 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_98 :
    b5a_03_evBoxOk 6 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_99 :
    b5a_03_evBoxOk 6 ⟨1241, 1243, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_100 :
    b5a_03_evBoxOk 6 ⟨1243, 1245, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_101 :
    b5a_03_evBoxOk 6 ⟨1245, 1247, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_102 :
    b5a_03_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_103 :
    b5a_03_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_104 :
    b5a_03_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_105 :
    b5a_03_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_106 :
    b5a_03_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_107 :
    b5a_03_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_108 :
    b5a_03_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_109 :
    b5a_03_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_110 :
    b5a_03_evBoxOk 6 ⟨1255, 1257, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_111 :
    b5a_03_evBoxOk 6 ⟨1257, 1259, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_112 :
    b5a_03_evBoxOk 6 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_113 :
    b5a_03_evBoxOk 6 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_114 :
    b5a_03_evBoxOk 6 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_115 :
    b5a_03_evBoxOk 6 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_116 :
    b5a_03_evBoxOk 6 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_117 :
    b5a_03_evBoxOk 6 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_118 :
    b5a_03_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_119 :
    b5a_03_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_120 :
    b5a_03_evBoxOk 6 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_121 :
    b5a_03_evBoxOk 6 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_122 :
    b5a_03_evBoxOk 6 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_123 :
    b5a_03_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_124 :
    b5a_03_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_125 :
    b5a_03_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_126 :
    b5a_03_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_127 :
    b5a_03_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_128 :
    b5a_03_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_129 :
    b5a_03_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_130 :
    b5a_03_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_131 :
    b5a_03_evBoxOk 6 ⟨1297, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_132 :
    b5a_03_evBoxOk 6 ⟨1301, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_133 :
    b5a_03_evBoxOk 6 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_134 :
    b5a_03_evBoxOk 6 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_135 :
    b5a_03_evBoxOk 6 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_136 :
    b5a_03_evBoxOk 6 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_137 :
    b5a_03_evBoxOk 6 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_138 :
    b5a_03_evBoxOk 6 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_139 :
    b5a_03_evBoxOk 6 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_140 :
    b5a_03_evBoxOk 6 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_141 :
    b5a_03_evBoxOk 6 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_142 :
    b5a_03_evBoxOk 6 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_143 :
    b5a_03_evBoxOk 6 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_144 :
    b5a_03_evBoxOk 6 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_145 :
    b5a_03_evBoxOk 6 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_146 :
    b5a_03_evBoxOk 6 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_147 :
    b5a_03_evBoxOk 6 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_148 :
    b5a_03_evBoxOk 6 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_149 :
    b5a_03_evBoxOk 6 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_150 :
    b5a_03_evBoxOk 6 ⟨1373, 1377, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_151 :
    b5a_03_evBoxOk 6 ⟨1377, 1381, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_152 :
    b5a_03_evBoxOk 6 ⟨1381, 1385, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_153 :
    b5a_03_evBoxOk 6 ⟨1385, 1389, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_154 :
    b5a_03_evBoxOk 6 ⟨1389, 1393, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_155 :
    b5a_03_evBoxOk 6 ⟨1393, 1397, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_156 :
    b5a_03_evBoxOk 6 ⟨1397, 1405, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_157 :
    b5a_03_evBoxOk 6 ⟨1405, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_158 :
    b5a_03_evBoxOk 6 ⟨1413, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_159 :
    b5a_03_evBoxOk 6 ⟨1421, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_160 :
    b5a_03_evBoxOk 6 ⟨1429, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_161 :
    b5a_03_evBoxOk 6 ⟨1437, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_162 :
    b5a_03_evBoxOk 6 ⟨1445, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_163 :
    b5a_03_evBoxOk 6 ⟨1453, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_164 :
    b5a_03_evBoxOk 6 ⟨1461, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_165 :
    b5a_03_evBoxOk 6 ⟨1469, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_166 :
    b5a_03_evBoxOk 6 ⟨1477, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_167 :
    b5a_03_evBoxOk 6 ⟨1485, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_168 :
    b5a_03_evBoxOk 6 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_169 :
    b5a_03_evBoxOk 6 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_170 :
    b5a_03_evBoxOk 6 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_171 :
    b5a_03_evBoxOk 6 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_172 :
    b5a_03_evBoxOk 6 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_173 :
    b5a_03_evBoxOk 6 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_174 :
    b5a_03_evBoxOk 6 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_175 :
    b5a_03_evBoxOk 6 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_176 :
    b5a_03_evBoxOk 6 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_177 :
    b5a_03_evBoxOk 6 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_178 :
    b5a_03_evBoxOk 6 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_179 :
    b5a_03_evBoxOk 6 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_180 :
    b5a_03_evBoxOk 6 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_181 :
    b5a_03_evBoxOk 6 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_182 :
    b5a_03_evBoxOk 6 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_183 :
    b5a_03_evBoxOk 6 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_184 :
    b5a_03_evBoxOk 6 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_185 :
    b5a_03_evBoxOk 6 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_186 :
    b5a_03_evBoxOk 6 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_187 :
    b5a_03_evBoxOk 6 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_188 :
    b5a_03_evBoxOk 6 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_189 :
    b5a_03_evBoxOk 6 ⟨1661, 1669, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_190 :
    b5a_03_evBoxOk 6 ⟨1669, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_191 :
    b5a_03_evBoxOk 6 ⟨1677, 1685, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_192 :
    b5a_03_evBoxOk 6 ⟨1685, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_193 :
    b5a_03_evBoxOk 6 ⟨1693, 1701, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_194 :
    b5a_03_evBoxOk 6 ⟨1701, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_195 :
    b5a_03_evBoxOk 6 ⟨1709, 1717, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_196 :
    b5a_03_evBoxOk 6 ⟨1717, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_197 :
    b5a_03_evBoxOk 6 ⟨1725, 1733, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_198 :
    b5a_03_evBoxOk 6 ⟨1733, 1749, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_199 :
    b5a_03_evBoxOk 6 ⟨1749, 1765, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_200 :
    b5a_03_evBoxOk 6 ⟨1765, 1781, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_201 :
    b5a_03_evBoxOk 6 ⟨1781, 1797, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_202 :
    b5a_03_evBoxOk 6 ⟨1797, 1813, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_203 :
    b5a_03_evBoxOk 6 ⟨1813, 1829, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_204 :
    b5a_03_evBoxOk 6 ⟨1829, 1845, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_205 :
    b5a_03_evBoxOk 6 ⟨1845, 1861, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_206 :
    b5a_03_evBoxOk 6 ⟨1861, 1877, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_207 :
    b5a_03_evBoxOk 6 ⟨1877, 1893, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_208 :
    b5a_03_evBoxOk 6 ⟨1893, 1909, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_209 :
    b5a_03_evBoxOk 6 ⟨1909, 1925, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_210 :
    b5a_03_evBoxOk 6 ⟨1925, 1941, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_211 :
    b5a_03_evBoxOk 6 ⟨1941, 1957, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_212 :
    b5a_03_evBoxOk 6 ⟨1957, 1973, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_213 :
    b5a_03_evBoxOk 6 ⟨1973, 1989, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_214 :
    b5a_03_evBoxOk 6 ⟨1989, 2005, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_215 :
    b5a_03_evBoxOk 6 ⟨2005, 2021, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_216 :
    b5a_03_evBoxOk 6 ⟨2021, 2037, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_217 :
    b5a_03_evBoxOk 6 ⟨2037, 2053, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_218 :
    b5a_03_evBoxOk 6 ⟨2053, 2069, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_219 :
    b5a_03_evBoxOk 6 ⟨2069, 2085, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_220 :
    b5a_03_evBoxOk 6 ⟨2085, 2101, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_221 :
    b5a_03_evBoxOk 6 ⟨2101, 2117, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_222 :
    b5a_03_evBoxOk 6 ⟨2117, 2133, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_223 :
    b5a_03_evBoxOk 6 ⟨2133, 2149, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_224 :
    b5a_03_evBoxOk 6 ⟨2149, 2165, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_225 :
    b5a_03_evBoxOk 6 ⟨2165, 2197, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_226 :
    b5a_03_evBoxOk 6 ⟨2197, 2229, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_227 :
    b5a_03_evBoxOk 6 ⟨2229, 2261, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_228 :
    b5a_03_evBoxOk 6 ⟨2261, 2293, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_229 :
    b5a_03_evBoxOk 6 ⟨2293, 2325, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_230 :
    b5a_03_evBoxOk 6 ⟨2325, 2357, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_231 :
    b5a_03_evBoxOk 6 ⟨2357, 2389, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_232 :
    b5a_03_evBoxOk 6 ⟨2389, 2421, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_233 :
    b5a_03_evBoxOk 6 ⟨2421, 2453, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_234 :
    b5a_03_evBoxOk 6 ⟨2453, 2485, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_235 :
    b5a_03_evBoxOk 6 ⟨2485, 2517, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_236 :
    b5a_03_evBoxOk 6 ⟨2517, 2549, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_237 :
    b5a_03_evBoxOk 6 ⟨2549, 2581, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_238 :
    b5a_03_evBoxOk 6 ⟨2581, 2613, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_239 :
    b5a_03_evBoxOk 6 ⟨2613, 2645, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_240 :
    b5a_03_evBoxOk 6 ⟨2645, 2677, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_241 :
    b5a_03_evBoxOk 6 ⟨2677, 2709, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_242 :
    b5a_03_evBoxOk 6 ⟨2709, 2741, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_243 :
    b5a_03_evBoxOk 6 ⟨2741, 2773, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_244 :
    b5a_03_evBoxOk 6 ⟨2773, 2805, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_245 :
    b5a_03_evBoxOk 6 ⟨2805, 2837, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_246 :
    b5a_03_evBoxOk 6 ⟨2837, 2901, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_247 :
    b5a_03_evBoxOk 6 ⟨2901, 2965, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_248 :
    b5a_03_evBoxOk 6 ⟨2965, 3029, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_249 :
    b5a_03_evBoxOk 6 ⟨3029, 3093, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_250 :
    b5a_03_evBoxOk 6 ⟨3093, 3157, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_251 :
    b5a_03_evBoxOk 6 ⟨3157, 3221, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_252 :
    b5a_03_evBoxOk 6 ⟨3221, 3285, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_253 :
    b5a_03_evBoxOk 6 ⟨3285, 3349, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_254 :
    b5a_03_evBoxOk 6 ⟨3349, 3413, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_255 :
    b5a_03_evBoxOk 6 ⟨3413, 3477, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_256 :
    b5a_03_evBoxOk 6 ⟨3477, 3541, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_257 :
    b5a_03_evBoxOk 6 ⟨3541, 3605, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_258 :
    b5a_03_evBoxOk 6 ⟨3605, 3669, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_259 :
    b5a_03_evBoxOk 6 ⟨3669, 3733, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_260 :
    b5a_03_evBoxOk 6 ⟨3733, 3797, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_261 :
    b5a_03_evBoxOk 6 ⟨3797, 3861, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_262 :
    b5a_03_evBoxOk 6 ⟨3861, 3925, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_263 :
    b5a_03_evBoxOk 6 ⟨3925, 3989, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_264 :
    b5a_03_evBoxOk 6 ⟨3989, 4053, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_265 :
    b5a_03_evBoxOk 6 ⟨4053, 4117, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_266 :
    b5a_03_evBoxOk 6 ⟨4117, 4181, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_267 :
    b5a_03_evBoxOk 6 ⟨4181, 4309, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_268 :
    b5a_03_evBoxOk 6 ⟨4309, 4437, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_269 :
    b5a_03_evBoxOk 6 ⟨4437, 4565, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_270 :
    b5a_03_evBoxOk 6 ⟨4565, 4693, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_271 :
    b5a_03_evBoxOk 6 ⟨4693, 4821, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_272 :
    b5a_03_evBoxOk 6 ⟨4821, 4949, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_273 :
    b5a_03_evBoxOk 6 ⟨4949, 5077, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_274 :
    b5a_03_evBoxOk 6 ⟨5077, 5205, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_275 :
    b5a_03_evBoxOk 6 ⟨5205, 5333, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_276 :
    b5a_03_evBoxOk 6 ⟨5333, 5461, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_277 :
    b5a_03_evBoxOk 6 ⟨5461, 5589, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_278 :
    b5a_03_evBoxOk 6 ⟨5589, 5717, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_279 :
    b5a_03_evBoxOk 6 ⟨5717, 5845, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_280 :
    b5a_03_evBoxOk 6 ⟨5845, 5973, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_281 :
    b5a_03_evBoxOk 6 ⟨5973, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5a_03_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      1121 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      7 1 (b5a_03_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_59 <|
  hr
private theorem b5a_03_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      1275 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      1121 128 (b5a_03_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_119 <|
  hr
private theorem b5a_03_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      1589 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      1275 128 (b5a_03_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_179 <|
  hr
private theorem b5a_03_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      2645 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      1589 128 (b5a_03_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_239 <|
  hr
private theorem b5a_03_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      2645 128 b5a_03_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_03_ev6_281 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5a_03_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_03_m11 b5a_03_m12 b5a_03_m22
      b5a_03_m11Col b5a_03_m12Col b5a_03_m22Col
      b5a_03_hsI b5a_03_hσI b5a_03_heI
      6 48 1
      7 1 b5a_03_ev6_boxes = true :=
  b5a_03_ev6_ok_s0 <|
  b5a_03_ev6_ok_s1 <|
  b5a_03_ev6_ok_s2 <|
  b5a_03_ev6_ok_s3 <|
  b5a_03_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
