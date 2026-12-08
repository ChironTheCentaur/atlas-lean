/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DTopSlab1baCore

/-!
# Single-Correlator Spinning Continuum Chunk 2 for `[0.51805, 0.518225] × [1.4250, ∞)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `top_1ba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem top_1ba_sp6_0 :
    top_1ba_boxOk 6 ⟨896, 897, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_1 :
    top_1ba_boxOk 6 ⟨897, 898, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_2 :
    top_1ba_boxOk 6 ⟨1796, 1797, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_3 :
    top_1ba_boxOk 6 ⟨1797, 1798, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_4 :
    top_1ba_boxOk 6 ⟨1798, 1799, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_5 :
    top_1ba_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_6 :
    top_1ba_boxOk 6 ⟨1800, 1801, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_7 :
    top_1ba_boxOk 6 ⟨3602, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_8 :
    top_1ba_boxOk 6 ⟨3603, 3604, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_9 :
    top_1ba_boxOk 6 ⟨3604, 3605, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_10 :
    top_1ba_boxOk 6 ⟨3605, 3606, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_11 :
    top_1ba_boxOk 6 ⟨3606, 3607, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_12 :
    top_1ba_boxOk 6 ⟨3607, 3608, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_13 :
    top_1ba_boxOk 6 ⟨3608, 3609, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_14 :
    top_1ba_boxOk 6 ⟨3609, 3610, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_15 :
    top_1ba_boxOk 6 ⟨1805, 1806, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_16 :
    top_1ba_boxOk 6 ⟨1806, 1807, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_17 :
    top_1ba_boxOk 6 ⟨1807, 1808, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_18 :
    top_1ba_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_19 :
    top_1ba_boxOk 6 ⟨1809, 1810, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_20 :
    top_1ba_boxOk 6 ⟨905, 906, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_21 :
    top_1ba_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_22 :
    top_1ba_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_23 :
    top_1ba_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_24 :
    top_1ba_boxOk 6 ⟨909, 910, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_25 :
    top_1ba_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_26 :
    top_1ba_boxOk 6 ⟨911, 913, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_27 :
    top_1ba_boxOk 6 ⟨913, 915, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_28 :
    top_1ba_boxOk 6 ⟨915, 917, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_29 :
    top_1ba_boxOk 6 ⟨917, 919, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_30 :
    top_1ba_boxOk 6 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_31 :
    top_1ba_boxOk 6 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_32 :
    top_1ba_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_33 :
    top_1ba_boxOk 6 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_34 :
    top_1ba_boxOk 6 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_35 :
    top_1ba_boxOk 6 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_36 :
    top_1ba_boxOk 6 ⟨931, 935, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_37 :
    top_1ba_boxOk 6 ⟨935, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_38 :
    top_1ba_boxOk 6 ⟨939, 943, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_39 :
    top_1ba_boxOk 6 ⟨943, 947, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_40 :
    top_1ba_boxOk 6 ⟨947, 951, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_41 :
    top_1ba_boxOk 6 ⟨951, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_42 :
    top_1ba_boxOk 6 ⟨955, 959, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_43 :
    top_1ba_boxOk 6 ⟨959, 963, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_44 :
    top_1ba_boxOk 6 ⟨963, 967, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_45 :
    top_1ba_boxOk 6 ⟨967, 971, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_46 :
    top_1ba_boxOk 6 ⟨971, 975, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_47 :
    top_1ba_boxOk 6 ⟨975, 979, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_48 :
    top_1ba_boxOk 6 ⟨979, 983, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_49 :
    top_1ba_boxOk 6 ⟨983, 987, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_50 :
    top_1ba_boxOk 6 ⟨987, 991, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_51 :
    top_1ba_boxOk 6 ⟨991, 995, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_52 :
    top_1ba_boxOk 6 ⟨995, 999, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_53 :
    top_1ba_boxOk 6 ⟨999, 1003, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_54 :
    top_1ba_boxOk 6 ⟨1003, 1007, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_55 :
    top_1ba_boxOk 6 ⟨1007, 1011, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_56 :
    top_1ba_boxOk 6 ⟨1011, 1015, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_57 :
    top_1ba_boxOk 6 ⟨1015, 1019, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_58 :
    top_1ba_boxOk 6 ⟨1019, 1023, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_59 :
    top_1ba_boxOk 6 ⟨1023, 1027, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_60 :
    top_1ba_boxOk 6 ⟨1027, 1031, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_61 :
    top_1ba_boxOk 6 ⟨1031, 1035, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_62 :
    top_1ba_boxOk 6 ⟨1035, 1039, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_63 :
    top_1ba_boxOk 6 ⟨1039, 1043, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_64 :
    top_1ba_boxOk 6 ⟨1043, 1047, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_65 :
    top_1ba_boxOk 6 ⟨1047, 1051, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_66 :
    top_1ba_boxOk 6 ⟨1051, 1055, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_67 :
    top_1ba_boxOk 6 ⟨1055, 1059, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_68 :
    top_1ba_boxOk 6 ⟨1059, 1063, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_69 :
    top_1ba_boxOk 6 ⟨1063, 1067, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_70 :
    top_1ba_boxOk 6 ⟨1067, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_71 :
    top_1ba_boxOk 6 ⟨1071, 1075, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_72 :
    top_1ba_boxOk 6 ⟨1075, 1079, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_73 :
    top_1ba_boxOk 6 ⟨1079, 1083, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_74 :
    top_1ba_boxOk 6 ⟨1083, 1087, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_75 :
    top_1ba_boxOk 6 ⟨1087, 1091, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_76 :
    top_1ba_boxOk 6 ⟨1091, 1095, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_77 :
    top_1ba_boxOk 6 ⟨1095, 1099, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_78 :
    top_1ba_boxOk 6 ⟨1099, 1103, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_79 :
    top_1ba_boxOk 6 ⟨1103, 1107, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_80 :
    top_1ba_boxOk 6 ⟨1107, 1111, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_81 :
    top_1ba_boxOk 6 ⟨1111, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_82 :
    top_1ba_boxOk 6 ⟨1115, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_83 :
    top_1ba_boxOk 6 ⟨1119, 1123, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_84 :
    top_1ba_boxOk 6 ⟨1123, 1127, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_85 :
    top_1ba_boxOk 6 ⟨1127, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_86 :
    top_1ba_boxOk 6 ⟨1131, 1135, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_87 :
    top_1ba_boxOk 6 ⟨1135, 1139, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_88 :
    top_1ba_boxOk 6 ⟨1139, 1143, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_89 :
    top_1ba_boxOk 6 ⟨1143, 1147, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_90 :
    top_1ba_boxOk 6 ⟨1147, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_91 :
    top_1ba_boxOk 6 ⟨1151, 1155, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_92 :
    top_1ba_boxOk 6 ⟨1155, 1159, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_93 :
    top_1ba_boxOk 6 ⟨1159, 1163, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_94 :
    top_1ba_boxOk 6 ⟨1163, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_95 :
    top_1ba_boxOk 6 ⟨1167, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_96 :
    top_1ba_boxOk 6 ⟨1171, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_97 :
    top_1ba_boxOk 6 ⟨1175, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_98 :
    top_1ba_boxOk 6 ⟨1179, 1183, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_99 :
    top_1ba_boxOk 6 ⟨1183, 1187, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_100 :
    top_1ba_boxOk 6 ⟨1187, 1189, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_101 :
    top_1ba_boxOk 6 ⟨1189, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_102 :
    top_1ba_boxOk 6 ⟨1191, 1193, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_103 :
    top_1ba_boxOk 6 ⟨1193, 1195, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_104 :
    top_1ba_boxOk 6 ⟨1195, 1197, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_105 :
    top_1ba_boxOk 6 ⟨1197, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_106 :
    top_1ba_boxOk 6 ⟨1199, 1201, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_107 :
    top_1ba_boxOk 6 ⟨1201, 1203, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_108 :
    top_1ba_boxOk 6 ⟨1203, 1205, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_109 :
    top_1ba_boxOk 6 ⟨1205, 1207, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_110 :
    top_1ba_boxOk 6 ⟨1207, 1209, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_111 :
    top_1ba_boxOk 6 ⟨1209, 1211, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_112 :
    top_1ba_boxOk 6 ⟨1211, 1213, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_113 :
    top_1ba_boxOk 6 ⟨1213, 1215, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_114 :
    top_1ba_boxOk 6 ⟨1215, 1217, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_115 :
    top_1ba_boxOk 6 ⟨1217, 1219, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_116 :
    top_1ba_boxOk 6 ⟨1219, 1221, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_117 :
    top_1ba_boxOk 6 ⟨1221, 1223, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_118 :
    top_1ba_boxOk 6 ⟨1223, 1225, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_119 :
    top_1ba_boxOk 6 ⟨1225, 1227, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_120 :
    top_1ba_boxOk 6 ⟨1227, 1229, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_121 :
    top_1ba_boxOk 6 ⟨1229, 1231, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_122 :
    top_1ba_boxOk 6 ⟨1231, 1233, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_123 :
    top_1ba_boxOk 6 ⟨1233, 1235, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_124 :
    top_1ba_boxOk 6 ⟨1235, 1237, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_125 :
    top_1ba_boxOk 6 ⟨1237, 1239, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_126 :
    top_1ba_boxOk 6 ⟨1239, 1241, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_127 :
    top_1ba_boxOk 6 ⟨1241, 1243, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_128 :
    top_1ba_boxOk 6 ⟨1243, 1245, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_129 :
    top_1ba_boxOk 6 ⟨1245, 1247, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_130 :
    top_1ba_boxOk 6 ⟨1247, 1249, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_131 :
    top_1ba_boxOk 6 ⟨1249, 1251, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_132 :
    top_1ba_boxOk 6 ⟨1251, 1253, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_133 :
    top_1ba_boxOk 6 ⟨1253, 1257, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_134 :
    top_1ba_boxOk 6 ⟨1257, 1261, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_135 :
    top_1ba_boxOk 6 ⟨1261, 1265, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_136 :
    top_1ba_boxOk 6 ⟨1265, 1269, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_137 :
    top_1ba_boxOk 6 ⟨1269, 1273, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_138 :
    top_1ba_boxOk 6 ⟨1273, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_139 :
    top_1ba_boxOk 6 ⟨1277, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_140 :
    top_1ba_boxOk 6 ⟨1281, 1285, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_141 :
    top_1ba_boxOk 6 ⟨1285, 1289, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_142 :
    top_1ba_boxOk 6 ⟨1289, 1293, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_143 :
    top_1ba_boxOk 6 ⟨1293, 1297, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_144 :
    top_1ba_boxOk 6 ⟨1297, 1301, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_145 :
    top_1ba_boxOk 6 ⟨1301, 1305, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_146 :
    top_1ba_boxOk 6 ⟨1305, 1313, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_147 :
    top_1ba_boxOk 6 ⟨1313, 1321, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_148 :
    top_1ba_boxOk 6 ⟨1321, 1329, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_149 :
    top_1ba_boxOk 6 ⟨1329, 1337, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_150 :
    top_1ba_boxOk 6 ⟨1337, 1345, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_151 :
    top_1ba_boxOk 6 ⟨1345, 1353, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_152 :
    top_1ba_boxOk 6 ⟨1353, 1361, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_153 :
    top_1ba_boxOk 6 ⟨1361, 1369, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_154 :
    top_1ba_boxOk 6 ⟨1369, 1377, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_155 :
    top_1ba_boxOk 6 ⟨1377, 1385, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_156 :
    top_1ba_boxOk 6 ⟨1385, 1393, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_157 :
    top_1ba_boxOk 6 ⟨1393, 1401, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_158 :
    top_1ba_boxOk 6 ⟨1401, 1409, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_159 :
    top_1ba_boxOk 6 ⟨1409, 1417, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_160 :
    top_1ba_boxOk 6 ⟨1417, 1433, 128, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_161 :
    top_1ba_boxOk 6 ⟨1433, 1449, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_162 :
    top_1ba_boxOk 6 ⟨1449, 1465, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_163 :
    top_1ba_boxOk 6 ⟨1465, 1481, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_164 :
    top_1ba_boxOk 6 ⟨1481, 1497, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_165 :
    top_1ba_boxOk 6 ⟨1497, 1513, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_166 :
    top_1ba_boxOk 6 ⟨1513, 1529, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_167 :
    top_1ba_boxOk 6 ⟨1529, 1545, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_168 :
    top_1ba_boxOk 6 ⟨1545, 1561, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_169 :
    top_1ba_boxOk 6 ⟨1561, 1577, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_170 :
    top_1ba_boxOk 6 ⟨1577, 1593, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_171 :
    top_1ba_boxOk 6 ⟨1593, 1609, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_172 :
    top_1ba_boxOk 6 ⟨1609, 1625, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_173 :
    top_1ba_boxOk 6 ⟨1625, 1641, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_174 :
    top_1ba_boxOk 6 ⟨1641, 1657, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_175 :
    top_1ba_boxOk 6 ⟨1657, 1689, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_176 :
    top_1ba_boxOk 6 ⟨1689, 1721, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_177 :
    top_1ba_boxOk 6 ⟨1721, 1753, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_178 :
    top_1ba_boxOk 6 ⟨1753, 1785, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_179 :
    top_1ba_boxOk 6 ⟨1785, 1817, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_180 :
    top_1ba_boxOk 6 ⟨1817, 1849, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_181 :
    top_1ba_boxOk 6 ⟨1849, 1881, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_182 :
    top_1ba_boxOk 6 ⟨1881, 1913, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_183 :
    top_1ba_boxOk 6 ⟨1913, 1945, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_184 :
    top_1ba_boxOk 6 ⟨1945, 1977, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_185 :
    top_1ba_boxOk 6 ⟨1977, 2009, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_186 :
    top_1ba_boxOk 6 ⟨2009, 2041, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_187 :
    top_1ba_boxOk 6 ⟨2041, 2073, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_188 :
    top_1ba_boxOk 6 ⟨2073, 2105, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_189 :
    top_1ba_boxOk 6 ⟨2105, 2137, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_190 :
    top_1ba_boxOk 6 ⟨2137, 2201, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_191 :
    top_1ba_boxOk 6 ⟨2201, 2265, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_192 :
    top_1ba_boxOk 6 ⟨2265, 2329, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_193 :
    top_1ba_boxOk 6 ⟨2329, 2393, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_194 :
    top_1ba_boxOk 6 ⟨2393, 2457, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_195 :
    top_1ba_boxOk 6 ⟨2457, 2521, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_196 :
    top_1ba_boxOk 6 ⟨2521, 2585, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_197 :
    top_1ba_boxOk 6 ⟨2585, 2649, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_198 :
    top_1ba_boxOk 6 ⟨2649, 2713, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_199 :
    top_1ba_boxOk 6 ⟨2713, 2777, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_200 :
    top_1ba_boxOk 6 ⟨2777, 2841, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_201 :
    top_1ba_boxOk 6 ⟨2841, 2905, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_202 :
    top_1ba_boxOk 6 ⟨2905, 2969, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_203 :
    top_1ba_boxOk 6 ⟨2969, 3097, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_204 :
    top_1ba_boxOk 6 ⟨3097, 3225, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_205 :
    top_1ba_boxOk 6 ⟨3225, 3353, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_206 :
    top_1ba_boxOk 6 ⟨3353, 3481, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_207 :
    top_1ba_boxOk 6 ⟨3481, 3609, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_208 :
    top_1ba_boxOk 6 ⟨3609, 3737, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_209 :
    top_1ba_boxOk 6 ⟨3737, 3865, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_210 :
    top_1ba_boxOk 6 ⟨3865, 3993, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_211 :
    top_1ba_boxOk 6 ⟨3993, 4121, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_212 :
    top_1ba_boxOk 6 ⟨4121, 4249, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_213 :
    top_1ba_boxOk 6 ⟨4249, 4377, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_214 :
    top_1ba_boxOk 6 ⟨4377, 4505, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_215 :
    top_1ba_boxOk 6 ⟨4505, 4633, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_216 :
    top_1ba_boxOk 6 ⟨4633, 4889, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_217 :
    top_1ba_boxOk 6 ⟨4889, 5145, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_218 :
    top_1ba_boxOk 6 ⟨5145, 5401, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_219 :
    top_1ba_boxOk 6 ⟨5401, 5657, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_220 :
    top_1ba_boxOk 6 ⟨5657, 5913, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_221 :
    top_1ba_boxOk 6 ⟨5913, 6169, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_222 :
    top_1ba_boxOk 6 ⟨6169, 6425, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_223 :
    top_1ba_boxOk 6 ⟨6425, 6681, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_224 :
    top_1ba_boxOk 6 ⟨6681, 6937, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_225 :
    top_1ba_boxOk 6 ⟨6937, 7193, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_226 :
    top_1ba_boxOk 6 ⟨14386, 14873, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_227 :
    top_1ba_boxOk 6 ⟨14873, 15360, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem top_1ba_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      1027 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      7 1 (top_1ba_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_59 <|
  hr
private theorem top_1ba_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      1227 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      1027 128 (top_1ba_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_119 <|
  hr
private theorem top_1ba_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      1817 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      1227 128 (top_1ba_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_179 <|
  hr
private theorem top_1ba_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      1817 128 top_1ba_sp6_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) top_1ba_sp6_227 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem top_1ba_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I top_1ba_m11 top_1ba_m11Col top_1ba_hsI
      6 60 1
      7 1 top_1ba_sp6_boxes = true :=
  top_1ba_sp6_ok_s0 <|
  top_1ba_sp6_ok_s1 <|
  top_1ba_sp6_ok_s2 <|
  top_1ba_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
