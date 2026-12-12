/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS56Core

/-!
# Single Spin Chunk 2 for `[0.51485, 0.51500] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS56` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS56_sp6_0 :
    ltS56_boxOk 6 ⟨1792, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_1 :
    ltS56_boxOk 6 ⟨1793, 1794, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_2 :
    ltS56_boxOk 6 ⟨1794, 1795, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_3 :
    ltS56_boxOk 6 ⟨1795, 1796, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_4 :
    ltS56_boxOk 6 ⟨1796, 1797, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_5 :
    ltS56_boxOk 6 ⟨1797, 1798, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_6 :
    ltS56_boxOk 6 ⟨3596, 3597, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_7 :
    ltS56_boxOk 6 ⟨3597, 3598, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_8 :
    ltS56_boxOk 6 ⟨3598, 3599, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_9 :
    ltS56_boxOk 6 ⟨3599, 3600, 512, 27, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_10 :
    ltS56_boxOk 6 ⟨7200, 7201, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_11 :
    ltS56_boxOk 6 ⟨7201, 7202, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_12 :
    ltS56_boxOk 6 ⟨7202, 7203, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_13 :
    ltS56_boxOk 6 ⟨7203, 7204, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_14 :
    ltS56_boxOk 6 ⟨7204, 7205, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_15 :
    ltS56_boxOk 6 ⟨7205, 7206, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_16 :
    ltS56_boxOk 6 ⟨7206, 7207, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_17 :
    ltS56_boxOk 6 ⟨7207, 7208, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_18 :
    ltS56_boxOk 6 ⟨3604, 3605, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_19 :
    ltS56_boxOk 6 ⟨3605, 3606, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_20 :
    ltS56_boxOk 6 ⟨3606, 3607, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_21 :
    ltS56_boxOk 6 ⟨3607, 3608, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_22 :
    ltS56_boxOk 6 ⟨1804, 1805, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_23 :
    ltS56_boxOk 6 ⟨1805, 1806, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_24 :
    ltS56_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_25 :
    ltS56_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_26 :
    ltS56_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_27 :
    ltS56_boxOk 6 ⟨1809, 1810, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_28 :
    ltS56_boxOk 6 ⟨905, 906, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_29 :
    ltS56_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_30 :
    ltS56_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_31 :
    ltS56_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_32 :
    ltS56_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_33 :
    ltS56_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_34 :
    ltS56_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_35 :
    ltS56_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_36 :
    ltS56_boxOk 6 ⟨913, 915, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_37 :
    ltS56_boxOk 6 ⟨915, 917, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_38 :
    ltS56_boxOk 6 ⟨917, 919, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_39 :
    ltS56_boxOk 6 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_40 :
    ltS56_boxOk 6 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_41 :
    ltS56_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_42 :
    ltS56_boxOk 6 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_43 :
    ltS56_boxOk 6 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_44 :
    ltS56_boxOk 6 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_45 :
    ltS56_boxOk 6 ⟨931, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_46 :
    ltS56_boxOk 6 ⟨933, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_47 :
    ltS56_boxOk 6 ⟨935, 937, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_48 :
    ltS56_boxOk 6 ⟨937, 939, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_49 :
    ltS56_boxOk 6 ⟨939, 943, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_50 :
    ltS56_boxOk 6 ⟨943, 947, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_51 :
    ltS56_boxOk 6 ⟨947, 951, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_52 :
    ltS56_boxOk 6 ⟨951, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_53 :
    ltS56_boxOk 6 ⟨955, 959, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_54 :
    ltS56_boxOk 6 ⟨959, 963, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_55 :
    ltS56_boxOk 6 ⟨963, 967, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_56 :
    ltS56_boxOk 6 ⟨967, 971, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_57 :
    ltS56_boxOk 6 ⟨971, 975, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_58 :
    ltS56_boxOk 6 ⟨975, 979, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_59 :
    ltS56_boxOk 6 ⟨979, 983, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_60 :
    ltS56_boxOk 6 ⟨983, 987, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_61 :
    ltS56_boxOk 6 ⟨987, 991, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_62 :
    ltS56_boxOk 6 ⟨991, 995, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_63 :
    ltS56_boxOk 6 ⟨995, 999, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_64 :
    ltS56_boxOk 6 ⟨999, 1003, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_65 :
    ltS56_boxOk 6 ⟨1003, 1007, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_66 :
    ltS56_boxOk 6 ⟨1007, 1011, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_67 :
    ltS56_boxOk 6 ⟨1011, 1015, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_68 :
    ltS56_boxOk 6 ⟨1015, 1019, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_69 :
    ltS56_boxOk 6 ⟨1019, 1023, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_70 :
    ltS56_boxOk 6 ⟨1023, 1027, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_71 :
    ltS56_boxOk 6 ⟨1027, 1031, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_72 :
    ltS56_boxOk 6 ⟨1031, 1035, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_73 :
    ltS56_boxOk 6 ⟨1035, 1039, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_74 :
    ltS56_boxOk 6 ⟨1039, 1043, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_75 :
    ltS56_boxOk 6 ⟨1043, 1047, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_76 :
    ltS56_boxOk 6 ⟨1047, 1051, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_77 :
    ltS56_boxOk 6 ⟨1051, 1055, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_78 :
    ltS56_boxOk 6 ⟨1055, 1059, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_79 :
    ltS56_boxOk 6 ⟨1059, 1063, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_80 :
    ltS56_boxOk 6 ⟨1063, 1067, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_81 :
    ltS56_boxOk 6 ⟨1067, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_82 :
    ltS56_boxOk 6 ⟨1071, 1075, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_83 :
    ltS56_boxOk 6 ⟨1075, 1079, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_84 :
    ltS56_boxOk 6 ⟨1079, 1083, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_85 :
    ltS56_boxOk 6 ⟨1083, 1087, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_86 :
    ltS56_boxOk 6 ⟨1087, 1091, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_87 :
    ltS56_boxOk 6 ⟨1091, 1095, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_88 :
    ltS56_boxOk 6 ⟨1095, 1099, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_89 :
    ltS56_boxOk 6 ⟨1099, 1103, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_90 :
    ltS56_boxOk 6 ⟨1103, 1107, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_91 :
    ltS56_boxOk 6 ⟨1107, 1111, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_92 :
    ltS56_boxOk 6 ⟨1111, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_93 :
    ltS56_boxOk 6 ⟨1115, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_94 :
    ltS56_boxOk 6 ⟨1119, 1123, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_95 :
    ltS56_boxOk 6 ⟨1123, 1127, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_96 :
    ltS56_boxOk 6 ⟨1127, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_97 :
    ltS56_boxOk 6 ⟨1131, 1135, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_98 :
    ltS56_boxOk 6 ⟨1135, 1139, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_99 :
    ltS56_boxOk 6 ⟨1139, 1143, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_100 :
    ltS56_boxOk 6 ⟨1143, 1147, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_101 :
    ltS56_boxOk 6 ⟨1147, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_102 :
    ltS56_boxOk 6 ⟨1151, 1155, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_103 :
    ltS56_boxOk 6 ⟨1155, 1159, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_104 :
    ltS56_boxOk 6 ⟨1159, 1163, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_105 :
    ltS56_boxOk 6 ⟨1163, 1167, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_106 :
    ltS56_boxOk 6 ⟨1167, 1171, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_107 :
    ltS56_boxOk 6 ⟨1171, 1175, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_108 :
    ltS56_boxOk 6 ⟨1175, 1179, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_109 :
    ltS56_boxOk 6 ⟨1179, 1183, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_110 :
    ltS56_boxOk 6 ⟨1183, 1187, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_111 :
    ltS56_boxOk 6 ⟨1187, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_112 :
    ltS56_boxOk 6 ⟨1191, 1195, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_113 :
    ltS56_boxOk 6 ⟨1195, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_114 :
    ltS56_boxOk 6 ⟨1199, 1203, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_115 :
    ltS56_boxOk 6 ⟨1203, 1207, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_116 :
    ltS56_boxOk 6 ⟨1207, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_117 :
    ltS56_boxOk 6 ⟨1209, 1211, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_118 :
    ltS56_boxOk 6 ⟨1211, 1213, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_119 :
    ltS56_boxOk 6 ⟨1213, 1215, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_120 :
    ltS56_boxOk 6 ⟨1215, 1217, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_121 :
    ltS56_boxOk 6 ⟨1217, 1219, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_122 :
    ltS56_boxOk 6 ⟨1219, 1221, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_123 :
    ltS56_boxOk 6 ⟨1221, 1223, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_124 :
    ltS56_boxOk 6 ⟨1223, 1225, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_125 :
    ltS56_boxOk 6 ⟨1225, 1227, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_126 :
    ltS56_boxOk 6 ⟨1227, 1229, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_127 :
    ltS56_boxOk 6 ⟨1229, 1231, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_128 :
    ltS56_boxOk 6 ⟨1231, 1233, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_129 :
    ltS56_boxOk 6 ⟨1233, 1235, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_130 :
    ltS56_boxOk 6 ⟨1235, 1237, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_131 :
    ltS56_boxOk 6 ⟨1237, 1238, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_132 :
    ltS56_boxOk 6 ⟨1238, 1239, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_133 :
    ltS56_boxOk 6 ⟨1239, 1240, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_134 :
    ltS56_boxOk 6 ⟨1240, 1241, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_135 :
    ltS56_boxOk 6 ⟨1241, 1242, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_136 :
    ltS56_boxOk 6 ⟨1242, 1243, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_137 :
    ltS56_boxOk 6 ⟨1243, 1244, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_138 :
    ltS56_boxOk 6 ⟨1244, 1245, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_139 :
    ltS56_boxOk 6 ⟨1245, 1246, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_140 :
    ltS56_boxOk 6 ⟨1246, 1247, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_141 :
    ltS56_boxOk 6 ⟨1247, 1248, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_142 :
    ltS56_boxOk 6 ⟨1248, 1249, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_143 :
    ltS56_boxOk 6 ⟨1249, 1250, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_144 :
    ltS56_boxOk 6 ⟨1250, 1251, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_145 :
    ltS56_boxOk 6 ⟨1251, 1252, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_146 :
    ltS56_boxOk 6 ⟨1252, 1253, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_147 :
    ltS56_boxOk 6 ⟨1253, 1254, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_148 :
    ltS56_boxOk 6 ⟨1254, 1255, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_149 :
    ltS56_boxOk 6 ⟨1255, 1256, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_150 :
    ltS56_boxOk 6 ⟨1256, 1257, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_151 :
    ltS56_boxOk 6 ⟨1257, 1258, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_152 :
    ltS56_boxOk 6 ⟨1258, 1259, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_153 :
    ltS56_boxOk 6 ⟨1259, 1261, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_154 :
    ltS56_boxOk 6 ⟨1261, 1263, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_155 :
    ltS56_boxOk 6 ⟨1263, 1265, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_156 :
    ltS56_boxOk 6 ⟨1265, 1267, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_157 :
    ltS56_boxOk 6 ⟨1267, 1269, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_158 :
    ltS56_boxOk 6 ⟨1269, 1271, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_159 :
    ltS56_boxOk 6 ⟨1271, 1273, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_160 :
    ltS56_boxOk 6 ⟨1273, 1275, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_161 :
    ltS56_boxOk 6 ⟨1275, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_162 :
    ltS56_boxOk 6 ⟨1277, 1279, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_163 :
    ltS56_boxOk 6 ⟨1279, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_164 :
    ltS56_boxOk 6 ⟨1281, 1283, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_165 :
    ltS56_boxOk 6 ⟨1283, 1287, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_166 :
    ltS56_boxOk 6 ⟨1287, 1291, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_167 :
    ltS56_boxOk 6 ⟨1291, 1295, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_168 :
    ltS56_boxOk 6 ⟨1295, 1299, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_169 :
    ltS56_boxOk 6 ⟨1299, 1303, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_170 :
    ltS56_boxOk 6 ⟨1303, 1307, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_171 :
    ltS56_boxOk 6 ⟨1307, 1311, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_172 :
    ltS56_boxOk 6 ⟨1311, 1315, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_173 :
    ltS56_boxOk 6 ⟨1315, 1319, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_174 :
    ltS56_boxOk 6 ⟨1319, 1323, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_175 :
    ltS56_boxOk 6 ⟨1323, 1327, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_176 :
    ltS56_boxOk 6 ⟨1327, 1331, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_177 :
    ltS56_boxOk 6 ⟨1331, 1335, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_178 :
    ltS56_boxOk 6 ⟨1335, 1343, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_179 :
    ltS56_boxOk 6 ⟨1343, 1351, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_180 :
    ltS56_boxOk 6 ⟨1351, 1359, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_181 :
    ltS56_boxOk 6 ⟨1359, 1367, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_182 :
    ltS56_boxOk 6 ⟨1367, 1375, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_183 :
    ltS56_boxOk 6 ⟨1375, 1383, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_184 :
    ltS56_boxOk 6 ⟨1383, 1391, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_185 :
    ltS56_boxOk 6 ⟨1391, 1399, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_186 :
    ltS56_boxOk 6 ⟨1399, 1407, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_187 :
    ltS56_boxOk 6 ⟨1407, 1415, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_188 :
    ltS56_boxOk 6 ⟨1415, 1423, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_189 :
    ltS56_boxOk 6 ⟨1423, 1431, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_190 :
    ltS56_boxOk 6 ⟨1431, 1439, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_191 :
    ltS56_boxOk 6 ⟨1439, 1447, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_192 :
    ltS56_boxOk 6 ⟨1447, 1463, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_193 :
    ltS56_boxOk 6 ⟨1463, 1479, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_194 :
    ltS56_boxOk 6 ⟨1479, 1495, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_195 :
    ltS56_boxOk 6 ⟨1495, 1511, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_196 :
    ltS56_boxOk 6 ⟨1511, 1527, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_197 :
    ltS56_boxOk 6 ⟨1527, 1543, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_198 :
    ltS56_boxOk 6 ⟨1543, 1559, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_199 :
    ltS56_boxOk 6 ⟨1559, 1575, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_200 :
    ltS56_boxOk 6 ⟨1575, 1591, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_201 :
    ltS56_boxOk 6 ⟨1591, 1607, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_202 :
    ltS56_boxOk 6 ⟨1607, 1623, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_203 :
    ltS56_boxOk 6 ⟨1623, 1639, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_204 :
    ltS56_boxOk 6 ⟨1639, 1655, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_205 :
    ltS56_boxOk 6 ⟨1655, 1671, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_206 :
    ltS56_boxOk 6 ⟨1671, 1703, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_207 :
    ltS56_boxOk 6 ⟨1703, 1735, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_208 :
    ltS56_boxOk 6 ⟨1735, 1767, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_209 :
    ltS56_boxOk 6 ⟨1767, 1799, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_210 :
    ltS56_boxOk 6 ⟨1799, 1831, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_211 :
    ltS56_boxOk 6 ⟨1831, 1863, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_212 :
    ltS56_boxOk 6 ⟨1863, 1895, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_213 :
    ltS56_boxOk 6 ⟨1895, 1927, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_214 :
    ltS56_boxOk 6 ⟨1927, 1959, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_215 :
    ltS56_boxOk 6 ⟨1959, 1991, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_216 :
    ltS56_boxOk 6 ⟨1991, 2023, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_217 :
    ltS56_boxOk 6 ⟨2023, 2055, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_218 :
    ltS56_boxOk 6 ⟨2055, 2087, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_219 :
    ltS56_boxOk 6 ⟨2087, 2151, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_220 :
    ltS56_boxOk 6 ⟨2151, 2215, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_221 :
    ltS56_boxOk 6 ⟨2215, 2279, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_222 :
    ltS56_boxOk 6 ⟨2279, 2343, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_223 :
    ltS56_boxOk 6 ⟨2343, 2407, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_224 :
    ltS56_boxOk 6 ⟨2407, 2471, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_225 :
    ltS56_boxOk 6 ⟨2471, 2535, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_226 :
    ltS56_boxOk 6 ⟨2535, 2599, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_227 :
    ltS56_boxOk 6 ⟨2599, 2663, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_228 :
    ltS56_boxOk 6 ⟨2663, 2727, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_229 :
    ltS56_boxOk 6 ⟨2727, 2791, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_230 :
    ltS56_boxOk 6 ⟨2791, 2855, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_231 :
    ltS56_boxOk 6 ⟨2855, 2983, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_232 :
    ltS56_boxOk 6 ⟨2983, 3111, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_233 :
    ltS56_boxOk 6 ⟨3111, 3239, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_234 :
    ltS56_boxOk 6 ⟨3239, 3367, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_235 :
    ltS56_boxOk 6 ⟨3367, 3495, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_236 :
    ltS56_boxOk 6 ⟨3495, 3623, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_237 :
    ltS56_boxOk 6 ⟨3623, 3751, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_238 :
    ltS56_boxOk 6 ⟨3751, 3879, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_239 :
    ltS56_boxOk 6 ⟨3879, 4007, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_240 :
    ltS56_boxOk 6 ⟨4007, 4135, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_241 :
    ltS56_boxOk 6 ⟨4135, 4263, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_242 :
    ltS56_boxOk 6 ⟨4263, 4391, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_243 :
    ltS56_boxOk 6 ⟨4391, 4647, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_244 :
    ltS56_boxOk 6 ⟨4647, 4903, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_245 :
    ltS56_boxOk 6 ⟨4903, 5159, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_246 :
    ltS56_boxOk 6 ⟨5159, 5415, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_247 :
    ltS56_boxOk 6 ⟨5415, 5671, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_248 :
    ltS56_boxOk 6 ⟨5671, 5927, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_249 :
    ltS56_boxOk 6 ⟨5927, 6183, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_250 :
    ltS56_boxOk 6 ⟨6183, 6439, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_251 :
    ltS56_boxOk 6 ⟨6439, 6695, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_252 :
    ltS56_boxOk 6 ⟨6695, 6951, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_253 :
    ltS56_boxOk 6 ⟨6951, 7207, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_254 :
    ltS56_boxOk 6 ⟨7207, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS56_sp6_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      983 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      7 1 (ltS56_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_59 <|
  hr
private theorem ltS56_sp6_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      1215 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      983 128 (ltS56_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_119 <|
  hr
private theorem ltS56_sp6_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      1351 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      1215 128 (ltS56_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_179 <|
  hr
private theorem ltS56_sp6_ok_s3 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      4007 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      1351 128 (ltS56_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_239 <|
  hr
private theorem ltS56_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      4007 128 ltS56_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS56_sp6_254 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS56_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS56_m11 ltS56_m11Col ltS56_hsI
      6 60 1
      7 1 ltS56_sp6_boxes = true :=
  ltS56_sp6_ok_s0 <|
  ltS56_sp6_ok_s1 <|
  ltS56_sp6_ok_s2 <|
  ltS56_sp6_ok_s3 <|
  ltS56_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
