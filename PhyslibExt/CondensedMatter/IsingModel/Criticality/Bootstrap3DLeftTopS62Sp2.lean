/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS62Core

/-!
# Single Spin Chunk 2 for `[0.51560, 0.51590] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS62` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS62_sp6_0 :
    ltS62_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_1 :
    ltS62_boxOk 6 ⟨1794, 1795, 256, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_2 :
    ltS62_boxOk 6 ⟨1795, 1796, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_3 :
    ltS62_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_4 :
    ltS62_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_5 :
    ltS62_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_6 :
    ltS62_boxOk 6 ⟨1799, 1800, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_7 :
    ltS62_boxOk 6 ⟨1800, 1801, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_8 :
    ltS62_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_9 :
    ltS62_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_10 :
    ltS62_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_11 :
    ltS62_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_12 :
    ltS62_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_13 :
    ltS62_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_14 :
    ltS62_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_15 :
    ltS62_boxOk 6 ⟨904, 905, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_16 :
    ltS62_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_17 :
    ltS62_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_18 :
    ltS62_boxOk 6 ⟨907, 908, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_19 :
    ltS62_boxOk 6 ⟨908, 909, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_20 :
    ltS62_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_21 :
    ltS62_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_22 :
    ltS62_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_23 :
    ltS62_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_24 :
    ltS62_boxOk 6 ⟨913, 915, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_25 :
    ltS62_boxOk 6 ⟨915, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_26 :
    ltS62_boxOk 6 ⟨917, 919, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_27 :
    ltS62_boxOk 6 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_28 :
    ltS62_boxOk 6 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_29 :
    ltS62_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_30 :
    ltS62_boxOk 6 ⟨925, 927, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_31 :
    ltS62_boxOk 6 ⟨927, 929, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_32 :
    ltS62_boxOk 6 ⟨929, 931, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_33 :
    ltS62_boxOk 6 ⟨931, 933, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_34 :
    ltS62_boxOk 6 ⟨933, 935, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_35 :
    ltS62_boxOk 6 ⟨935, 937, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_36 :
    ltS62_boxOk 6 ⟨937, 941, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_37 :
    ltS62_boxOk 6 ⟨941, 945, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_38 :
    ltS62_boxOk 6 ⟨945, 949, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_39 :
    ltS62_boxOk 6 ⟨949, 953, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_40 :
    ltS62_boxOk 6 ⟨953, 957, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_41 :
    ltS62_boxOk 6 ⟨957, 961, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_42 :
    ltS62_boxOk 6 ⟨961, 965, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_43 :
    ltS62_boxOk 6 ⟨965, 969, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_44 :
    ltS62_boxOk 6 ⟨969, 973, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_45 :
    ltS62_boxOk 6 ⟨973, 977, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_46 :
    ltS62_boxOk 6 ⟨977, 981, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_47 :
    ltS62_boxOk 6 ⟨981, 985, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_48 :
    ltS62_boxOk 6 ⟨985, 989, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_49 :
    ltS62_boxOk 6 ⟨989, 993, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_50 :
    ltS62_boxOk 6 ⟨993, 997, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_51 :
    ltS62_boxOk 6 ⟨997, 1001, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_52 :
    ltS62_boxOk 6 ⟨1001, 1005, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_53 :
    ltS62_boxOk 6 ⟨1005, 1009, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_54 :
    ltS62_boxOk 6 ⟨1009, 1013, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_55 :
    ltS62_boxOk 6 ⟨1013, 1017, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_56 :
    ltS62_boxOk 6 ⟨1017, 1021, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_57 :
    ltS62_boxOk 6 ⟨1021, 1025, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_58 :
    ltS62_boxOk 6 ⟨1025, 1029, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_59 :
    ltS62_boxOk 6 ⟨1029, 1033, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_60 :
    ltS62_boxOk 6 ⟨1033, 1037, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_61 :
    ltS62_boxOk 6 ⟨1037, 1041, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_62 :
    ltS62_boxOk 6 ⟨1041, 1045, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_63 :
    ltS62_boxOk 6 ⟨1045, 1049, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_64 :
    ltS62_boxOk 6 ⟨1049, 1053, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_65 :
    ltS62_boxOk 6 ⟨1053, 1057, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_66 :
    ltS62_boxOk 6 ⟨1057, 1061, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_67 :
    ltS62_boxOk 6 ⟨1061, 1065, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_68 :
    ltS62_boxOk 6 ⟨1065, 1069, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_69 :
    ltS62_boxOk 6 ⟨1069, 1073, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_70 :
    ltS62_boxOk 6 ⟨1073, 1077, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_71 :
    ltS62_boxOk 6 ⟨1077, 1081, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_72 :
    ltS62_boxOk 6 ⟨1081, 1085, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_73 :
    ltS62_boxOk 6 ⟨1085, 1089, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_74 :
    ltS62_boxOk 6 ⟨1089, 1093, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_75 :
    ltS62_boxOk 6 ⟨1093, 1097, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_76 :
    ltS62_boxOk 6 ⟨1097, 1101, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_77 :
    ltS62_boxOk 6 ⟨1101, 1105, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_78 :
    ltS62_boxOk 6 ⟨1105, 1109, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_79 :
    ltS62_boxOk 6 ⟨1109, 1113, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_80 :
    ltS62_boxOk 6 ⟨1113, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_81 :
    ltS62_boxOk 6 ⟨1117, 1121, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_82 :
    ltS62_boxOk 6 ⟨1121, 1125, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_83 :
    ltS62_boxOk 6 ⟨1125, 1129, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_84 :
    ltS62_boxOk 6 ⟨1129, 1133, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_85 :
    ltS62_boxOk 6 ⟨1133, 1137, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_86 :
    ltS62_boxOk 6 ⟨1137, 1141, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_87 :
    ltS62_boxOk 6 ⟨1141, 1145, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_88 :
    ltS62_boxOk 6 ⟨1145, 1149, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_89 :
    ltS62_boxOk 6 ⟨1149, 1153, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_90 :
    ltS62_boxOk 6 ⟨1153, 1157, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_91 :
    ltS62_boxOk 6 ⟨1157, 1161, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_92 :
    ltS62_boxOk 6 ⟨1161, 1165, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_93 :
    ltS62_boxOk 6 ⟨1165, 1169, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_94 :
    ltS62_boxOk 6 ⟨1169, 1173, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_95 :
    ltS62_boxOk 6 ⟨1173, 1177, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_96 :
    ltS62_boxOk 6 ⟨1177, 1181, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_97 :
    ltS62_boxOk 6 ⟨1181, 1185, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_98 :
    ltS62_boxOk 6 ⟨1185, 1189, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_99 :
    ltS62_boxOk 6 ⟨1189, 1193, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_100 :
    ltS62_boxOk 6 ⟨1193, 1197, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_101 :
    ltS62_boxOk 6 ⟨1197, 1201, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_102 :
    ltS62_boxOk 6 ⟨1201, 1205, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_103 :
    ltS62_boxOk 6 ⟨1205, 1207, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_104 :
    ltS62_boxOk 6 ⟨1207, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_105 :
    ltS62_boxOk 6 ⟨1209, 1211, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_106 :
    ltS62_boxOk 6 ⟨1211, 1213, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_107 :
    ltS62_boxOk 6 ⟨1213, 1215, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_108 :
    ltS62_boxOk 6 ⟨1215, 1217, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_109 :
    ltS62_boxOk 6 ⟨1217, 1219, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_110 :
    ltS62_boxOk 6 ⟨1219, 1221, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_111 :
    ltS62_boxOk 6 ⟨1221, 1223, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_112 :
    ltS62_boxOk 6 ⟨1223, 1225, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_113 :
    ltS62_boxOk 6 ⟨1225, 1227, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_114 :
    ltS62_boxOk 6 ⟨1227, 1229, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_115 :
    ltS62_boxOk 6 ⟨1229, 1231, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_116 :
    ltS62_boxOk 6 ⟨1231, 1233, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_117 :
    ltS62_boxOk 6 ⟨1233, 1235, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_118 :
    ltS62_boxOk 6 ⟨1235, 1237, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_119 :
    ltS62_boxOk 6 ⟨1237, 1239, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_120 :
    ltS62_boxOk 6 ⟨1239, 1241, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_121 :
    ltS62_boxOk 6 ⟨1241, 1243, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_122 :
    ltS62_boxOk 6 ⟨1243, 1245, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_123 :
    ltS62_boxOk 6 ⟨1245, 1247, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_124 :
    ltS62_boxOk 6 ⟨1247, 1249, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_125 :
    ltS62_boxOk 6 ⟨1249, 1251, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_126 :
    ltS62_boxOk 6 ⟨1251, 1253, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_127 :
    ltS62_boxOk 6 ⟨1253, 1255, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_128 :
    ltS62_boxOk 6 ⟨1255, 1257, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_129 :
    ltS62_boxOk 6 ⟨1257, 1259, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_130 :
    ltS62_boxOk 6 ⟨1259, 1261, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_131 :
    ltS62_boxOk 6 ⟨1261, 1263, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_132 :
    ltS62_boxOk 6 ⟨1263, 1265, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_133 :
    ltS62_boxOk 6 ⟨1265, 1267, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_134 :
    ltS62_boxOk 6 ⟨1267, 1269, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_135 :
    ltS62_boxOk 6 ⟨1269, 1271, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_136 :
    ltS62_boxOk 6 ⟨1271, 1273, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_137 :
    ltS62_boxOk 6 ⟨1273, 1275, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_138 :
    ltS62_boxOk 6 ⟨1275, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_139 :
    ltS62_boxOk 6 ⟨1277, 1279, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_140 :
    ltS62_boxOk 6 ⟨1279, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_141 :
    ltS62_boxOk 6 ⟨1281, 1283, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_142 :
    ltS62_boxOk 6 ⟨1283, 1285, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_143 :
    ltS62_boxOk 6 ⟨1285, 1289, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_144 :
    ltS62_boxOk 6 ⟨1289, 1293, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_145 :
    ltS62_boxOk 6 ⟨1293, 1297, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_146 :
    ltS62_boxOk 6 ⟨1297, 1301, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_147 :
    ltS62_boxOk 6 ⟨1301, 1305, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_148 :
    ltS62_boxOk 6 ⟨1305, 1309, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_149 :
    ltS62_boxOk 6 ⟨1309, 1313, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_150 :
    ltS62_boxOk 6 ⟨1313, 1317, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_151 :
    ltS62_boxOk 6 ⟨1317, 1321, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_152 :
    ltS62_boxOk 6 ⟨1321, 1325, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_153 :
    ltS62_boxOk 6 ⟨1325, 1329, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_154 :
    ltS62_boxOk 6 ⟨1329, 1333, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_155 :
    ltS62_boxOk 6 ⟨1333, 1337, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_156 :
    ltS62_boxOk 6 ⟨1337, 1341, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_157 :
    ltS62_boxOk 6 ⟨1341, 1345, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_158 :
    ltS62_boxOk 6 ⟨1345, 1349, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_159 :
    ltS62_boxOk 6 ⟨1349, 1357, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_160 :
    ltS62_boxOk 6 ⟨1357, 1365, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_161 :
    ltS62_boxOk 6 ⟨1365, 1373, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_162 :
    ltS62_boxOk 6 ⟨1373, 1381, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_163 :
    ltS62_boxOk 6 ⟨1381, 1389, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_164 :
    ltS62_boxOk 6 ⟨1389, 1397, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_165 :
    ltS62_boxOk 6 ⟨1397, 1405, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_166 :
    ltS62_boxOk 6 ⟨1405, 1413, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_167 :
    ltS62_boxOk 6 ⟨1413, 1421, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_168 :
    ltS62_boxOk 6 ⟨1421, 1429, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_169 :
    ltS62_boxOk 6 ⟨1429, 1437, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_170 :
    ltS62_boxOk 6 ⟨1437, 1445, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_171 :
    ltS62_boxOk 6 ⟨1445, 1453, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_172 :
    ltS62_boxOk 6 ⟨1453, 1461, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_173 :
    ltS62_boxOk 6 ⟨1461, 1469, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_174 :
    ltS62_boxOk 6 ⟨1469, 1477, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_175 :
    ltS62_boxOk 6 ⟨1477, 1485, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_176 :
    ltS62_boxOk 6 ⟨1485, 1501, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_177 :
    ltS62_boxOk 6 ⟨1501, 1517, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_178 :
    ltS62_boxOk 6 ⟨1517, 1533, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_179 :
    ltS62_boxOk 6 ⟨1533, 1549, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_180 :
    ltS62_boxOk 6 ⟨1549, 1565, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_181 :
    ltS62_boxOk 6 ⟨1565, 1581, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_182 :
    ltS62_boxOk 6 ⟨1581, 1597, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_183 :
    ltS62_boxOk 6 ⟨1597, 1613, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_184 :
    ltS62_boxOk 6 ⟨1613, 1629, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_185 :
    ltS62_boxOk 6 ⟨1629, 1645, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_186 :
    ltS62_boxOk 6 ⟨1645, 1661, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_187 :
    ltS62_boxOk 6 ⟨1661, 1677, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_188 :
    ltS62_boxOk 6 ⟨1677, 1693, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_189 :
    ltS62_boxOk 6 ⟨1693, 1709, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_190 :
    ltS62_boxOk 6 ⟨1709, 1725, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_191 :
    ltS62_boxOk 6 ⟨1725, 1741, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_192 :
    ltS62_boxOk 6 ⟨1741, 1757, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_193 :
    ltS62_boxOk 6 ⟨1757, 1789, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_194 :
    ltS62_boxOk 6 ⟨1789, 1821, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_195 :
    ltS62_boxOk 6 ⟨1821, 1853, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_196 :
    ltS62_boxOk 6 ⟨1853, 1885, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_197 :
    ltS62_boxOk 6 ⟨1885, 1917, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_198 :
    ltS62_boxOk 6 ⟨1917, 1949, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_199 :
    ltS62_boxOk 6 ⟨1949, 1981, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_200 :
    ltS62_boxOk 6 ⟨1981, 2013, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_201 :
    ltS62_boxOk 6 ⟨2013, 2045, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_202 :
    ltS62_boxOk 6 ⟨2045, 2077, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_203 :
    ltS62_boxOk 6 ⟨2077, 2109, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_204 :
    ltS62_boxOk 6 ⟨2109, 2141, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_205 :
    ltS62_boxOk 6 ⟨2141, 2173, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_206 :
    ltS62_boxOk 6 ⟨2173, 2205, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_207 :
    ltS62_boxOk 6 ⟨2205, 2237, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_208 :
    ltS62_boxOk 6 ⟨2237, 2269, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_209 :
    ltS62_boxOk 6 ⟨2269, 2333, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_210 :
    ltS62_boxOk 6 ⟨2333, 2397, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_211 :
    ltS62_boxOk 6 ⟨2397, 2461, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_212 :
    ltS62_boxOk 6 ⟨2461, 2525, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_213 :
    ltS62_boxOk 6 ⟨2525, 2589, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_214 :
    ltS62_boxOk 6 ⟨2589, 2653, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_215 :
    ltS62_boxOk 6 ⟨2653, 2717, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_216 :
    ltS62_boxOk 6 ⟨2717, 2781, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_217 :
    ltS62_boxOk 6 ⟨2781, 2845, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_218 :
    ltS62_boxOk 6 ⟨2845, 2909, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_219 :
    ltS62_boxOk 6 ⟨2909, 2973, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_220 :
    ltS62_boxOk 6 ⟨2973, 3037, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_221 :
    ltS62_boxOk 6 ⟨3037, 3101, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_222 :
    ltS62_boxOk 6 ⟨3101, 3165, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_223 :
    ltS62_boxOk 6 ⟨3165, 3229, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_224 :
    ltS62_boxOk 6 ⟨3229, 3357, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_225 :
    ltS62_boxOk 6 ⟨3357, 3485, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_226 :
    ltS62_boxOk 6 ⟨3485, 3613, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_227 :
    ltS62_boxOk 6 ⟨3613, 3741, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_228 :
    ltS62_boxOk 6 ⟨3741, 3869, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_229 :
    ltS62_boxOk 6 ⟨3869, 3997, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_230 :
    ltS62_boxOk 6 ⟨3997, 4125, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_231 :
    ltS62_boxOk 6 ⟨4125, 4253, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_232 :
    ltS62_boxOk 6 ⟨4253, 4381, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_233 :
    ltS62_boxOk 6 ⟨4381, 4509, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_234 :
    ltS62_boxOk 6 ⟨4509, 4637, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_235 :
    ltS62_boxOk 6 ⟨4637, 4765, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_236 :
    ltS62_boxOk 6 ⟨4765, 4893, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_237 :
    ltS62_boxOk 6 ⟨4893, 5021, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_238 :
    ltS62_boxOk 6 ⟨5021, 5277, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_239 :
    ltS62_boxOk 6 ⟨5277, 5533, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_240 :
    ltS62_boxOk 6 ⟨5533, 5789, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_241 :
    ltS62_boxOk 6 ⟨5789, 6045, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_242 :
    ltS62_boxOk 6 ⟨6045, 6301, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_243 :
    ltS62_boxOk 6 ⟨6301, 6557, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_244 :
    ltS62_boxOk 6 ⟨6557, 6813, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_245 :
    ltS62_boxOk 6 ⟨6813, 7069, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_246 :
    ltS62_boxOk 6 ⟨7069, 7325, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_247 :
    ltS62_boxOk 6 ⟨7325, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      1033 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      7 1 (ltS62_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_59 <|
  hr
private theorem ltS62_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      1239 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      1033 128 (ltS62_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_119 <|
  hr
private theorem ltS62_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      1549 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      1239 128 (ltS62_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_179 <|
  hr
private theorem ltS62_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      5533 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      1549 128 (ltS62_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_239 <|
  hr
private theorem ltS62_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      5533 128 ltS62_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp6_247 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS62_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      6 60 1
      7 1 ltS62_sp6_boxes = true :=
  ltS62_sp6_ok_s0 <|
  ltS62_sp6_ok_s1 <|
  ltS62_sp6_ok_s2 <|
  ltS62_sp6_ok_s3 <|
  ltS62_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
