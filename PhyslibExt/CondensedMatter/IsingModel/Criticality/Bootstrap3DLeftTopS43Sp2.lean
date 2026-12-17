/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS43Core

/-!
# Single Spin Chunk 2 for `[0.51125, 0.51185] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS43` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS43_sp6_0 :
    ltS43_boxOk 6 ⟨1792, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_1 :
    ltS43_boxOk 6 ⟨1793, 1794, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_2 :
    ltS43_boxOk 6 ⟨1794, 1795, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_3 :
    ltS43_boxOk 6 ⟨1795, 1796, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_4 :
    ltS43_boxOk 6 ⟨3592, 3593, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_5 :
    ltS43_boxOk 6 ⟨3593, 3594, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_6 :
    ltS43_boxOk 6 ⟨3594, 3595, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_7 :
    ltS43_boxOk 6 ⟨3595, 3596, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_8 :
    ltS43_boxOk 6 ⟨3596, 3597, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_9 :
    ltS43_boxOk 6 ⟨3597, 3598, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_10 :
    ltS43_boxOk 6 ⟨3598, 3599, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_11 :
    ltS43_boxOk 6 ⟨3599, 3600, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_12 :
    ltS43_boxOk 6 ⟨3600, 3601, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_13 :
    ltS43_boxOk 6 ⟨3601, 3602, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_14 :
    ltS43_boxOk 6 ⟨3602, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_15 :
    ltS43_boxOk 6 ⟨3603, 3604, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_16 :
    ltS43_boxOk 6 ⟨1802, 1803, 256, 27, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_17 :
    ltS43_boxOk 6 ⟨1803, 1804, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_18 :
    ltS43_boxOk 6 ⟨1804, 1805, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_19 :
    ltS43_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_20 :
    ltS43_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_21 :
    ltS43_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_22 :
    ltS43_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_23 :
    ltS43_boxOk 6 ⟨1809, 1810, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_24 :
    ltS43_boxOk 6 ⟨905, 906, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_25 :
    ltS43_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_26 :
    ltS43_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_27 :
    ltS43_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_28 :
    ltS43_boxOk 6 ⟨909, 910, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_29 :
    ltS43_boxOk 6 ⟨910, 911, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_30 :
    ltS43_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_31 :
    ltS43_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_32 :
    ltS43_boxOk 6 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_33 :
    ltS43_boxOk 6 ⟨914, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_34 :
    ltS43_boxOk 6 ⟨915, 917, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_35 :
    ltS43_boxOk 6 ⟨917, 919, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_36 :
    ltS43_boxOk 6 ⟨919, 921, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_37 :
    ltS43_boxOk 6 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_38 :
    ltS43_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_39 :
    ltS43_boxOk 6 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_40 :
    ltS43_boxOk 6 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_41 :
    ltS43_boxOk 6 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_42 :
    ltS43_boxOk 6 ⟨931, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_43 :
    ltS43_boxOk 6 ⟨933, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_44 :
    ltS43_boxOk 6 ⟨935, 937, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_45 :
    ltS43_boxOk 6 ⟨937, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_46 :
    ltS43_boxOk 6 ⟨939, 941, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_47 :
    ltS43_boxOk 6 ⟨941, 943, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_48 :
    ltS43_boxOk 6 ⟨943, 945, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_49 :
    ltS43_boxOk 6 ⟨945, 947, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_50 :
    ltS43_boxOk 6 ⟨947, 951, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_51 :
    ltS43_boxOk 6 ⟨951, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_52 :
    ltS43_boxOk 6 ⟨955, 959, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_53 :
    ltS43_boxOk 6 ⟨959, 963, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_54 :
    ltS43_boxOk 6 ⟨963, 967, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_55 :
    ltS43_boxOk 6 ⟨967, 971, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_56 :
    ltS43_boxOk 6 ⟨971, 975, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_57 :
    ltS43_boxOk 6 ⟨975, 979, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_58 :
    ltS43_boxOk 6 ⟨979, 983, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_59 :
    ltS43_boxOk 6 ⟨983, 987, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_60 :
    ltS43_boxOk 6 ⟨987, 991, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_61 :
    ltS43_boxOk 6 ⟨991, 995, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_62 :
    ltS43_boxOk 6 ⟨995, 999, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_63 :
    ltS43_boxOk 6 ⟨999, 1003, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_64 :
    ltS43_boxOk 6 ⟨1003, 1007, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_65 :
    ltS43_boxOk 6 ⟨1007, 1011, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_66 :
    ltS43_boxOk 6 ⟨1011, 1015, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_67 :
    ltS43_boxOk 6 ⟨1015, 1019, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_68 :
    ltS43_boxOk 6 ⟨1019, 1023, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_69 :
    ltS43_boxOk 6 ⟨1023, 1027, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_70 :
    ltS43_boxOk 6 ⟨1027, 1031, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_71 :
    ltS43_boxOk 6 ⟨1031, 1035, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_72 :
    ltS43_boxOk 6 ⟨1035, 1039, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_73 :
    ltS43_boxOk 6 ⟨1039, 1043, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_74 :
    ltS43_boxOk 6 ⟨1043, 1047, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_75 :
    ltS43_boxOk 6 ⟨1047, 1051, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_76 :
    ltS43_boxOk 6 ⟨1051, 1055, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_77 :
    ltS43_boxOk 6 ⟨1055, 1059, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_78 :
    ltS43_boxOk 6 ⟨1059, 1063, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_79 :
    ltS43_boxOk 6 ⟨1063, 1067, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_80 :
    ltS43_boxOk 6 ⟨1067, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_81 :
    ltS43_boxOk 6 ⟨1071, 1075, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_82 :
    ltS43_boxOk 6 ⟨1075, 1079, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_83 :
    ltS43_boxOk 6 ⟨1079, 1083, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_84 :
    ltS43_boxOk 6 ⟨1083, 1087, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_85 :
    ltS43_boxOk 6 ⟨1087, 1091, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_86 :
    ltS43_boxOk 6 ⟨1091, 1095, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_87 :
    ltS43_boxOk 6 ⟨1095, 1099, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_88 :
    ltS43_boxOk 6 ⟨1099, 1103, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_89 :
    ltS43_boxOk 6 ⟨1103, 1107, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_90 :
    ltS43_boxOk 6 ⟨1107, 1111, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_91 :
    ltS43_boxOk 6 ⟨1111, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_92 :
    ltS43_boxOk 6 ⟨1115, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_93 :
    ltS43_boxOk 6 ⟨1119, 1123, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_94 :
    ltS43_boxOk 6 ⟨1123, 1127, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_95 :
    ltS43_boxOk 6 ⟨1127, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_96 :
    ltS43_boxOk 6 ⟨1131, 1135, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_97 :
    ltS43_boxOk 6 ⟨1135, 1139, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_98 :
    ltS43_boxOk 6 ⟨1139, 1143, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_99 :
    ltS43_boxOk 6 ⟨1143, 1147, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_100 :
    ltS43_boxOk 6 ⟨1147, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_101 :
    ltS43_boxOk 6 ⟨1151, 1155, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_102 :
    ltS43_boxOk 6 ⟨1155, 1159, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_103 :
    ltS43_boxOk 6 ⟨1159, 1163, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_104 :
    ltS43_boxOk 6 ⟨1163, 1167, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_105 :
    ltS43_boxOk 6 ⟨1167, 1171, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_106 :
    ltS43_boxOk 6 ⟨1171, 1175, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_107 :
    ltS43_boxOk 6 ⟨1175, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_108 :
    ltS43_boxOk 6 ⟨1179, 1183, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_109 :
    ltS43_boxOk 6 ⟨1183, 1187, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_110 :
    ltS43_boxOk 6 ⟨1187, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_111 :
    ltS43_boxOk 6 ⟨1191, 1195, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_112 :
    ltS43_boxOk 6 ⟨1195, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_113 :
    ltS43_boxOk 6 ⟨1199, 1203, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_114 :
    ltS43_boxOk 6 ⟨1203, 1205, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_115 :
    ltS43_boxOk 6 ⟨1205, 1207, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_116 :
    ltS43_boxOk 6 ⟨1207, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_117 :
    ltS43_boxOk 6 ⟨1209, 1211, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_118 :
    ltS43_boxOk 6 ⟨1211, 1213, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_119 :
    ltS43_boxOk 6 ⟨1213, 1215, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_120 :
    ltS43_boxOk 6 ⟨1215, 1217, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_121 :
    ltS43_boxOk 6 ⟨1217, 1219, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_122 :
    ltS43_boxOk 6 ⟨1219, 1221, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_123 :
    ltS43_boxOk 6 ⟨1221, 1223, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_124 :
    ltS43_boxOk 6 ⟨1223, 1225, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_125 :
    ltS43_boxOk 6 ⟨1225, 1227, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_126 :
    ltS43_boxOk 6 ⟨1227, 1229, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_127 :
    ltS43_boxOk 6 ⟨1229, 1231, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_128 :
    ltS43_boxOk 6 ⟨1231, 1233, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_129 :
    ltS43_boxOk 6 ⟨1233, 1235, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_130 :
    ltS43_boxOk 6 ⟨1235, 1237, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_131 :
    ltS43_boxOk 6 ⟨1237, 1239, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_132 :
    ltS43_boxOk 6 ⟨1239, 1241, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_133 :
    ltS43_boxOk 6 ⟨1241, 1243, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_134 :
    ltS43_boxOk 6 ⟨1243, 1245, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_135 :
    ltS43_boxOk 6 ⟨1245, 1246, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_136 :
    ltS43_boxOk 6 ⟨1246, 1247, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_137 :
    ltS43_boxOk 6 ⟨1247, 1248, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_138 :
    ltS43_boxOk 6 ⟨1248, 1249, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_139 :
    ltS43_boxOk 6 ⟨1249, 1250, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_140 :
    ltS43_boxOk 6 ⟨1250, 1251, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_141 :
    ltS43_boxOk 6 ⟨1251, 1252, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_142 :
    ltS43_boxOk 6 ⟨626, 627, 64, 26, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_143 :
    ltS43_boxOk 6 ⟨627, 628, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_144 :
    ltS43_boxOk 6 ⟨628, 629, 64, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_145 :
    ltS43_boxOk 6 ⟨629, 630, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_146 :
    ltS43_boxOk 6 ⟨630, 631, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_147 :
    ltS43_boxOk 6 ⟨631, 632, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_148 :
    ltS43_boxOk 6 ⟨632, 633, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_149 :
    ltS43_boxOk 6 ⟨633, 634, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_150 :
    ltS43_boxOk 6 ⟨634, 635, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_151 :
    ltS43_boxOk 6 ⟨635, 636, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_152 :
    ltS43_boxOk 6 ⟨636, 637, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_153 :
    ltS43_boxOk 6 ⟨637, 638, 64, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_154 :
    ltS43_boxOk 6 ⟨638, 639, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_155 :
    ltS43_boxOk 6 ⟨639, 640, 64, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_156 :
    ltS43_boxOk 6 ⟨640, 641, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_157 :
    ltS43_boxOk 6 ⟨641, 642, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_158 :
    ltS43_boxOk 6 ⟨642, 643, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_159 :
    ltS43_boxOk 6 ⟨643, 645, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_160 :
    ltS43_boxOk 6 ⟨645, 647, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_161 :
    ltS43_boxOk 6 ⟨647, 649, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_162 :
    ltS43_boxOk 6 ⟨649, 651, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_163 :
    ltS43_boxOk 6 ⟨651, 653, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_164 :
    ltS43_boxOk 6 ⟨653, 655, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_165 :
    ltS43_boxOk 6 ⟨655, 657, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_166 :
    ltS43_boxOk 6 ⟨657, 659, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_167 :
    ltS43_boxOk 6 ⟨659, 661, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_168 :
    ltS43_boxOk 6 ⟨661, 663, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_169 :
    ltS43_boxOk 6 ⟨663, 665, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_170 :
    ltS43_boxOk 6 ⟨665, 667, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_171 :
    ltS43_boxOk 6 ⟨667, 669, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_172 :
    ltS43_boxOk 6 ⟨669, 671, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_173 :
    ltS43_boxOk 6 ⟨671, 673, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_174 :
    ltS43_boxOk 6 ⟨673, 677, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_175 :
    ltS43_boxOk 6 ⟨677, 681, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_176 :
    ltS43_boxOk 6 ⟨681, 685, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_177 :
    ltS43_boxOk 6 ⟨685, 689, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_178 :
    ltS43_boxOk 6 ⟨689, 693, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_179 :
    ltS43_boxOk 6 ⟨693, 697, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_180 :
    ltS43_boxOk 6 ⟨697, 701, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_181 :
    ltS43_boxOk 6 ⟨701, 705, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_182 :
    ltS43_boxOk 6 ⟨705, 709, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_183 :
    ltS43_boxOk 6 ⟨709, 713, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_184 :
    ltS43_boxOk 6 ⟨713, 717, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_185 :
    ltS43_boxOk 6 ⟨717, 721, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_186 :
    ltS43_boxOk 6 ⟨721, 725, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_187 :
    ltS43_boxOk 6 ⟨725, 729, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_188 :
    ltS43_boxOk 6 ⟨729, 733, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_189 :
    ltS43_boxOk 6 ⟨733, 737, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_190 :
    ltS43_boxOk 6 ⟨737, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_191 :
    ltS43_boxOk 6 ⟨745, 753, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_192 :
    ltS43_boxOk 6 ⟨753, 761, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_193 :
    ltS43_boxOk 6 ⟨761, 769, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_194 :
    ltS43_boxOk 6 ⟨769, 777, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_195 :
    ltS43_boxOk 6 ⟨777, 785, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_196 :
    ltS43_boxOk 6 ⟨785, 793, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_197 :
    ltS43_boxOk 6 ⟨793, 801, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_198 :
    ltS43_boxOk 6 ⟨801, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_199 :
    ltS43_boxOk 6 ⟨809, 817, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_200 :
    ltS43_boxOk 6 ⟨817, 825, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_201 :
    ltS43_boxOk 6 ⟨825, 833, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_202 :
    ltS43_boxOk 6 ⟨833, 841, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_203 :
    ltS43_boxOk 6 ⟨841, 849, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_204 :
    ltS43_boxOk 6 ⟨849, 857, 64, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_205 :
    ltS43_boxOk 6 ⟨857, 873, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_206 :
    ltS43_boxOk 6 ⟨873, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_207 :
    ltS43_boxOk 6 ⟨889, 905, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_208 :
    ltS43_boxOk 6 ⟨905, 921, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_209 :
    ltS43_boxOk 6 ⟨921, 937, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_210 :
    ltS43_boxOk 6 ⟨937, 953, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_211 :
    ltS43_boxOk 6 ⟨953, 969, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_212 :
    ltS43_boxOk 6 ⟨969, 985, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_213 :
    ltS43_boxOk 6 ⟨985, 1001, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_214 :
    ltS43_boxOk 6 ⟨1001, 1017, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_215 :
    ltS43_boxOk 6 ⟨1017, 1033, 64, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_216 :
    ltS43_boxOk 6 ⟨1033, 1049, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_217 :
    ltS43_boxOk 6 ⟨1049, 1065, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_218 :
    ltS43_boxOk 6 ⟨1065, 1081, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_219 :
    ltS43_boxOk 6 ⟨1081, 1113, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_220 :
    ltS43_boxOk 6 ⟨1113, 1145, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_221 :
    ltS43_boxOk 6 ⟨1145, 1177, 64, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_222 :
    ltS43_boxOk 6 ⟨1177, 1209, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_223 :
    ltS43_boxOk 6 ⟨1209, 1241, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_224 :
    ltS43_boxOk 6 ⟨1241, 1273, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_225 :
    ltS43_boxOk 6 ⟨1273, 1305, 64, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_226 :
    ltS43_boxOk 6 ⟨1305, 1337, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_227 :
    ltS43_boxOk 6 ⟨1337, 1369, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_228 :
    ltS43_boxOk 6 ⟨1369, 1401, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_229 :
    ltS43_boxOk 6 ⟨1401, 1433, 64, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_230 :
    ltS43_boxOk 6 ⟨1433, 1465, 64, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_231 :
    ltS43_boxOk 6 ⟨1465, 1529, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_232 :
    ltS43_boxOk 6 ⟨1529, 1593, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_233 :
    ltS43_boxOk 6 ⟨1593, 1657, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_234 :
    ltS43_boxOk 6 ⟨1657, 1721, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_235 :
    ltS43_boxOk 6 ⟨1721, 1785, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_236 :
    ltS43_boxOk 6 ⟨1785, 1849, 64, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_237 :
    ltS43_boxOk 6 ⟨1849, 1913, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_238 :
    ltS43_boxOk 6 ⟨1913, 1977, 64, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_239 :
    ltS43_boxOk 6 ⟨1977, 2041, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_240 :
    ltS43_boxOk 6 ⟨2041, 2105, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_241 :
    ltS43_boxOk 6 ⟨2105, 2169, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_242 :
    ltS43_boxOk 6 ⟨2169, 2233, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_243 :
    ltS43_boxOk 6 ⟨2233, 2361, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_244 :
    ltS43_boxOk 6 ⟨2361, 2489, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_245 :
    ltS43_boxOk 6 ⟨2489, 2617, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_246 :
    ltS43_boxOk 6 ⟨2617, 2745, 64, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_247 :
    ltS43_boxOk 6 ⟨2745, 2873, 64, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_248 :
    ltS43_boxOk 6 ⟨2873, 3001, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_249 :
    ltS43_boxOk 6 ⟨3001, 3129, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_250 :
    ltS43_boxOk 6 ⟨3129, 3257, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_251 :
    ltS43_boxOk 6 ⟨3257, 3385, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_252 :
    ltS43_boxOk 6 ⟨3385, 3513, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_253 :
    ltS43_boxOk 6 ⟨3513, 3641, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_254 :
    ltS43_boxOk 6 ⟨3641, 3840, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS43_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      987 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      7 1 (ltS43_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_59 <|
  hr
private theorem ltS43_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      1215 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      987 128 (ltS43_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_119 <|
  hr
private theorem ltS43_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      697 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      1215 128 (ltS43_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_179 <|
  hr
private theorem ltS43_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      2041 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      697 64 (ltS43_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_239 <|
  hr
private theorem ltS43_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      2041 64 ltS43_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS43_sp6_254 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS43_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS43_m11 ltS43_m11Col ltS43_hsI
      6 60 1
      7 1 ltS43_sp6_boxes = true :=
  ltS43_sp6_ok_s0 <|
  ltS43_sp6_ok_s1 <|
  ltS43_sp6_ok_s2 <|
  ltS43_sp6_ok_s3 <|
  ltS43_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
