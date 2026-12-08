/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS27Core

/-!
# Single Spin Chunk 2 for `[0.505550, 0.505700] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS27` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS27_sp6_0 :
    ltS27_boxOk 6 ⟨3584, 3585, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_1 :
    ltS27_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_2 :
    ltS27_boxOk 6 ⟨3586, 3587, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_3 :
    ltS27_boxOk 6 ⟨3587, 3588, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_4 :
    ltS27_boxOk 6 ⟨3588, 3589, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_5 :
    ltS27_boxOk 6 ⟨3589, 3590, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_6 :
    ltS27_boxOk 6 ⟨3590, 3591, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_7 :
    ltS27_boxOk 6 ⟨3591, 3592, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_8 :
    ltS27_boxOk 6 ⟨3592, 3593, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_9 :
    ltS27_boxOk 6 ⟨3593, 3594, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_10 :
    ltS27_boxOk 6 ⟨3594, 3595, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_11 :
    ltS27_boxOk 6 ⟨3595, 3596, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_12 :
    ltS27_boxOk 6 ⟨3596, 3597, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_13 :
    ltS27_boxOk 6 ⟨3597, 3598, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_14 :
    ltS27_boxOk 6 ⟨1799, 1800, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_15 :
    ltS27_boxOk 6 ⟨1800, 1801, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_16 :
    ltS27_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_17 :
    ltS27_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_18 :
    ltS27_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_19 :
    ltS27_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_20 :
    ltS27_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_21 :
    ltS27_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_22 :
    ltS27_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_23 :
    ltS27_boxOk 6 ⟨904, 905, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_24 :
    ltS27_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_25 :
    ltS27_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_26 :
    ltS27_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_27 :
    ltS27_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_28 :
    ltS27_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_29 :
    ltS27_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_30 :
    ltS27_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_31 :
    ltS27_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_32 :
    ltS27_boxOk 6 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_33 :
    ltS27_boxOk 6 ⟨914, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_34 :
    ltS27_boxOk 6 ⟨915, 916, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_35 :
    ltS27_boxOk 6 ⟨916, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_36 :
    ltS27_boxOk 6 ⟨917, 919, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_37 :
    ltS27_boxOk 6 ⟨919, 921, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_38 :
    ltS27_boxOk 6 ⟨921, 923, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_39 :
    ltS27_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_40 :
    ltS27_boxOk 6 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_41 :
    ltS27_boxOk 6 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_42 :
    ltS27_boxOk 6 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_43 :
    ltS27_boxOk 6 ⟨931, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_44 :
    ltS27_boxOk 6 ⟨933, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_45 :
    ltS27_boxOk 6 ⟨935, 937, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_46 :
    ltS27_boxOk 6 ⟨937, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_47 :
    ltS27_boxOk 6 ⟨939, 941, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_48 :
    ltS27_boxOk 6 ⟨941, 943, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_49 :
    ltS27_boxOk 6 ⟨943, 945, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_50 :
    ltS27_boxOk 6 ⟨945, 947, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_51 :
    ltS27_boxOk 6 ⟨947, 949, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_52 :
    ltS27_boxOk 6 ⟨949, 951, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_53 :
    ltS27_boxOk 6 ⟨951, 953, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_54 :
    ltS27_boxOk 6 ⟨953, 955, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_55 :
    ltS27_boxOk 6 ⟨955, 957, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_56 :
    ltS27_boxOk 6 ⟨957, 959, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_57 :
    ltS27_boxOk 6 ⟨959, 961, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_58 :
    ltS27_boxOk 6 ⟨961, 963, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_59 :
    ltS27_boxOk 6 ⟨963, 965, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_60 :
    ltS27_boxOk 6 ⟨965, 967, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_61 :
    ltS27_boxOk 6 ⟨967, 969, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_62 :
    ltS27_boxOk 6 ⟨969, 971, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_63 :
    ltS27_boxOk 6 ⟨971, 973, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_64 :
    ltS27_boxOk 6 ⟨973, 975, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_65 :
    ltS27_boxOk 6 ⟨975, 979, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_66 :
    ltS27_boxOk 6 ⟨979, 983, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_67 :
    ltS27_boxOk 6 ⟨983, 987, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_68 :
    ltS27_boxOk 6 ⟨987, 991, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_69 :
    ltS27_boxOk 6 ⟨991, 995, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_70 :
    ltS27_boxOk 6 ⟨995, 999, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_71 :
    ltS27_boxOk 6 ⟨999, 1003, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_72 :
    ltS27_boxOk 6 ⟨1003, 1007, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_73 :
    ltS27_boxOk 6 ⟨1007, 1011, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_74 :
    ltS27_boxOk 6 ⟨1011, 1015, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_75 :
    ltS27_boxOk 6 ⟨1015, 1019, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_76 :
    ltS27_boxOk 6 ⟨1019, 1023, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_77 :
    ltS27_boxOk 6 ⟨1023, 1027, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_78 :
    ltS27_boxOk 6 ⟨1027, 1031, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_79 :
    ltS27_boxOk 6 ⟨1031, 1035, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_80 :
    ltS27_boxOk 6 ⟨1035, 1039, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_81 :
    ltS27_boxOk 6 ⟨1039, 1043, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_82 :
    ltS27_boxOk 6 ⟨1043, 1047, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_83 :
    ltS27_boxOk 6 ⟨1047, 1051, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_84 :
    ltS27_boxOk 6 ⟨1051, 1055, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_85 :
    ltS27_boxOk 6 ⟨1055, 1059, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_86 :
    ltS27_boxOk 6 ⟨1059, 1063, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_87 :
    ltS27_boxOk 6 ⟨1063, 1067, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_88 :
    ltS27_boxOk 6 ⟨1067, 1071, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_89 :
    ltS27_boxOk 6 ⟨1071, 1075, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_90 :
    ltS27_boxOk 6 ⟨1075, 1079, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_91 :
    ltS27_boxOk 6 ⟨1079, 1083, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_92 :
    ltS27_boxOk 6 ⟨1083, 1087, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_93 :
    ltS27_boxOk 6 ⟨1087, 1091, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_94 :
    ltS27_boxOk 6 ⟨1091, 1095, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_95 :
    ltS27_boxOk 6 ⟨1095, 1099, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_96 :
    ltS27_boxOk 6 ⟨1099, 1103, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_97 :
    ltS27_boxOk 6 ⟨1103, 1107, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_98 :
    ltS27_boxOk 6 ⟨1107, 1111, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_99 :
    ltS27_boxOk 6 ⟨1111, 1113, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_100 :
    ltS27_boxOk 6 ⟨1113, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_101 :
    ltS27_boxOk 6 ⟨1115, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_102 :
    ltS27_boxOk 6 ⟨1117, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_103 :
    ltS27_boxOk 6 ⟨1119, 1121, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_104 :
    ltS27_boxOk 6 ⟨1121, 1123, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_105 :
    ltS27_boxOk 6 ⟨1123, 1125, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_106 :
    ltS27_boxOk 6 ⟨1125, 1127, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_107 :
    ltS27_boxOk 6 ⟨1127, 1129, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_108 :
    ltS27_boxOk 6 ⟨1129, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_109 :
    ltS27_boxOk 6 ⟨1131, 1133, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_110 :
    ltS27_boxOk 6 ⟨1133, 1135, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_111 :
    ltS27_boxOk 6 ⟨1135, 1137, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_112 :
    ltS27_boxOk 6 ⟨1137, 1139, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_113 :
    ltS27_boxOk 6 ⟨1139, 1141, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_114 :
    ltS27_boxOk 6 ⟨1141, 1143, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_115 :
    ltS27_boxOk 6 ⟨1143, 1145, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_116 :
    ltS27_boxOk 6 ⟨1145, 1147, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_117 :
    ltS27_boxOk 6 ⟨1147, 1149, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_118 :
    ltS27_boxOk 6 ⟨1149, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_119 :
    ltS27_boxOk 6 ⟨1151, 1153, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_120 :
    ltS27_boxOk 6 ⟨1153, 1155, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_121 :
    ltS27_boxOk 6 ⟨1155, 1157, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_122 :
    ltS27_boxOk 6 ⟨1157, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_123 :
    ltS27_boxOk 6 ⟨1159, 1161, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_124 :
    ltS27_boxOk 6 ⟨1161, 1163, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_125 :
    ltS27_boxOk 6 ⟨1163, 1165, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_126 :
    ltS27_boxOk 6 ⟨1165, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_127 :
    ltS27_boxOk 6 ⟨1167, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_128 :
    ltS27_boxOk 6 ⟨1169, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_129 :
    ltS27_boxOk 6 ⟨1171, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_130 :
    ltS27_boxOk 6 ⟨1173, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_131 :
    ltS27_boxOk 6 ⟨1175, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_132 :
    ltS27_boxOk 6 ⟨1177, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_133 :
    ltS27_boxOk 6 ⟨1179, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_134 :
    ltS27_boxOk 6 ⟨1181, 1183, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_135 :
    ltS27_boxOk 6 ⟨1183, 1185, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_136 :
    ltS27_boxOk 6 ⟨1185, 1187, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_137 :
    ltS27_boxOk 6 ⟨1187, 1189, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_138 :
    ltS27_boxOk 6 ⟨1189, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_139 :
    ltS27_boxOk 6 ⟨1191, 1193, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_140 :
    ltS27_boxOk 6 ⟨1193, 1195, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_141 :
    ltS27_boxOk 6 ⟨1195, 1197, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_142 :
    ltS27_boxOk 6 ⟨1197, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_143 :
    ltS27_boxOk 6 ⟨1199, 1201, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_144 :
    ltS27_boxOk 6 ⟨1201, 1203, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_145 :
    ltS27_boxOk 6 ⟨1203, 1205, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_146 :
    ltS27_boxOk 6 ⟨1205, 1207, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_147 :
    ltS27_boxOk 6 ⟨1207, 1209, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_148 :
    ltS27_boxOk 6 ⟨1209, 1210, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_149 :
    ltS27_boxOk 6 ⟨1210, 1211, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_150 :
    ltS27_boxOk 6 ⟨1211, 1212, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_151 :
    ltS27_boxOk 6 ⟨1212, 1213, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_152 :
    ltS27_boxOk 6 ⟨1213, 1214, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_153 :
    ltS27_boxOk 6 ⟨1214, 1215, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_154 :
    ltS27_boxOk 6 ⟨1215, 1216, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_155 :
    ltS27_boxOk 6 ⟨1216, 1217, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_156 :
    ltS27_boxOk 6 ⟨1217, 1218, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_157 :
    ltS27_boxOk 6 ⟨1218, 1219, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_158 :
    ltS27_boxOk 6 ⟨1219, 1220, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_159 :
    ltS27_boxOk 6 ⟨1220, 1221, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_160 :
    ltS27_boxOk 6 ⟨1221, 1222, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_161 :
    ltS27_boxOk 6 ⟨1222, 1223, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_162 :
    ltS27_boxOk 6 ⟨1223, 1224, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_163 :
    ltS27_boxOk 6 ⟨1224, 1225, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_164 :
    ltS27_boxOk 6 ⟨1225, 1226, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_165 :
    ltS27_boxOk 6 ⟨1226, 1227, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_166 :
    ltS27_boxOk 6 ⟨1227, 1228, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_167 :
    ltS27_boxOk 6 ⟨1228, 1229, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_168 :
    ltS27_boxOk 6 ⟨1229, 1230, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_169 :
    ltS27_boxOk 6 ⟨1230, 1231, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_170 :
    ltS27_boxOk 6 ⟨1231, 1232, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_171 :
    ltS27_boxOk 6 ⟨1232, 1233, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_172 :
    ltS27_boxOk 6 ⟨1233, 1234, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_173 :
    ltS27_boxOk 6 ⟨1234, 1235, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_174 :
    ltS27_boxOk 6 ⟨1235, 1236, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_175 :
    ltS27_boxOk 6 ⟨1236, 1237, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_176 :
    ltS27_boxOk 6 ⟨1237, 1238, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_177 :
    ltS27_boxOk 6 ⟨1238, 1239, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_178 :
    ltS27_boxOk 6 ⟨2478, 2479, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_179 :
    ltS27_boxOk 6 ⟨2479, 2480, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_180 :
    ltS27_boxOk 6 ⟨2480, 2481, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_181 :
    ltS27_boxOk 6 ⟨2481, 2482, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_182 :
    ltS27_boxOk 6 ⟨2482, 2483, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_183 :
    ltS27_boxOk 6 ⟨2483, 2484, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_184 :
    ltS27_boxOk 6 ⟨2484, 2485, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_185 :
    ltS27_boxOk 6 ⟨2485, 2486, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_186 :
    ltS27_boxOk 6 ⟨2486, 2487, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_187 :
    ltS27_boxOk 6 ⟨2487, 2488, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_188 :
    ltS27_boxOk 6 ⟨2488, 2489, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_189 :
    ltS27_boxOk 6 ⟨2489, 2490, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_190 :
    ltS27_boxOk 6 ⟨2490, 2491, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_191 :
    ltS27_boxOk 6 ⟨2491, 2492, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_192 :
    ltS27_boxOk 6 ⟨2492, 2493, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_193 :
    ltS27_boxOk 6 ⟨2493, 2494, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_194 :
    ltS27_boxOk 6 ⟨2494, 2495, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_195 :
    ltS27_boxOk 6 ⟨2495, 2496, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_196 :
    ltS27_boxOk 6 ⟨2496, 2497, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_197 :
    ltS27_boxOk 6 ⟨2497, 2498, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_198 :
    ltS27_boxOk 6 ⟨2498, 2499, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_199 :
    ltS27_boxOk 6 ⟨2499, 2500, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_200 :
    ltS27_boxOk 6 ⟨2500, 2501, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_201 :
    ltS27_boxOk 6 ⟨2501, 2502, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_202 :
    ltS27_boxOk 6 ⟨2502, 2503, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_203 :
    ltS27_boxOk 6 ⟨2503, 2504, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_204 :
    ltS27_boxOk 6 ⟨2504, 2505, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_205 :
    ltS27_boxOk 6 ⟨2505, 2506, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_206 :
    ltS27_boxOk 6 ⟨2506, 2507, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_207 :
    ltS27_boxOk 6 ⟨2507, 2508, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_208 :
    ltS27_boxOk 6 ⟨2508, 2509, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_209 :
    ltS27_boxOk 6 ⟨2509, 2510, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_210 :
    ltS27_boxOk 6 ⟨2510, 2511, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_211 :
    ltS27_boxOk 6 ⟨2511, 2512, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_212 :
    ltS27_boxOk 6 ⟨2512, 2513, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_213 :
    ltS27_boxOk 6 ⟨2513, 2514, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_214 :
    ltS27_boxOk 6 ⟨2514, 2515, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_215 :
    ltS27_boxOk 6 ⟨2515, 2516, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_216 :
    ltS27_boxOk 6 ⟨2516, 2517, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_217 :
    ltS27_boxOk 6 ⟨2517, 2518, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_218 :
    ltS27_boxOk 6 ⟨2518, 2519, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_219 :
    ltS27_boxOk 6 ⟨2519, 2520, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_220 :
    ltS27_boxOk 6 ⟨2520, 2521, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_221 :
    ltS27_boxOk 6 ⟨2521, 2522, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_222 :
    ltS27_boxOk 6 ⟨2522, 2523, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_223 :
    ltS27_boxOk 6 ⟨2523, 2524, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_224 :
    ltS27_boxOk 6 ⟨2524, 2525, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_225 :
    ltS27_boxOk 6 ⟨2525, 2526, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_226 :
    ltS27_boxOk 6 ⟨2526, 2527, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_227 :
    ltS27_boxOk 6 ⟨2527, 2528, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_228 :
    ltS27_boxOk 6 ⟨2528, 2529, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_229 :
    ltS27_boxOk 6 ⟨2529, 2531, 256, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_230 :
    ltS27_boxOk 6 ⟨2531, 2533, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_231 :
    ltS27_boxOk 6 ⟨2533, 2535, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_232 :
    ltS27_boxOk 6 ⟨2535, 2537, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_233 :
    ltS27_boxOk 6 ⟨2537, 2539, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_234 :
    ltS27_boxOk 6 ⟨2539, 2541, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_235 :
    ltS27_boxOk 6 ⟨2541, 2543, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_236 :
    ltS27_boxOk 6 ⟨2543, 2545, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_237 :
    ltS27_boxOk 6 ⟨2545, 2547, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_238 :
    ltS27_boxOk 6 ⟨2547, 2549, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_239 :
    ltS27_boxOk 6 ⟨2549, 2551, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_240 :
    ltS27_boxOk 6 ⟨2551, 2553, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_241 :
    ltS27_boxOk 6 ⟨2553, 2555, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_242 :
    ltS27_boxOk 6 ⟨2555, 2557, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_243 :
    ltS27_boxOk 6 ⟨2557, 2559, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_244 :
    ltS27_boxOk 6 ⟨2559, 2561, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_245 :
    ltS27_boxOk 6 ⟨2561, 2563, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_246 :
    ltS27_boxOk 6 ⟨2563, 2565, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_247 :
    ltS27_boxOk 6 ⟨2565, 2567, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_248 :
    ltS27_boxOk 6 ⟨2567, 2569, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_249 :
    ltS27_boxOk 6 ⟨2569, 2571, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_250 :
    ltS27_boxOk 6 ⟨2571, 2573, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_251 :
    ltS27_boxOk 6 ⟨2573, 2575, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_252 :
    ltS27_boxOk 6 ⟨2575, 2577, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_253 :
    ltS27_boxOk 6 ⟨2577, 2579, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_254 :
    ltS27_boxOk 6 ⟨2579, 2581, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_255 :
    ltS27_boxOk 6 ⟨2581, 2583, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_256 :
    ltS27_boxOk 6 ⟨2583, 2587, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_257 :
    ltS27_boxOk 6 ⟨2587, 2591, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_258 :
    ltS27_boxOk 6 ⟨2591, 2595, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_259 :
    ltS27_boxOk 6 ⟨2595, 2599, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_260 :
    ltS27_boxOk 6 ⟨2599, 2603, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_261 :
    ltS27_boxOk 6 ⟨2603, 2607, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_262 :
    ltS27_boxOk 6 ⟨2607, 2611, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_263 :
    ltS27_boxOk 6 ⟨2611, 2615, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_264 :
    ltS27_boxOk 6 ⟨2615, 2619, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_265 :
    ltS27_boxOk 6 ⟨2619, 2623, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_266 :
    ltS27_boxOk 6 ⟨2623, 2627, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_267 :
    ltS27_boxOk 6 ⟨2627, 2631, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_268 :
    ltS27_boxOk 6 ⟨2631, 2635, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_269 :
    ltS27_boxOk 6 ⟨2635, 2639, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_270 :
    ltS27_boxOk 6 ⟨2639, 2643, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_271 :
    ltS27_boxOk 6 ⟨2643, 2647, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_272 :
    ltS27_boxOk 6 ⟨2647, 2651, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_273 :
    ltS27_boxOk 6 ⟨2651, 2655, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_274 :
    ltS27_boxOk 6 ⟨2655, 2659, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_275 :
    ltS27_boxOk 6 ⟨2659, 2663, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_276 :
    ltS27_boxOk 6 ⟨2663, 2667, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_277 :
    ltS27_boxOk 6 ⟨2667, 2671, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_278 :
    ltS27_boxOk 6 ⟨2671, 2675, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_279 :
    ltS27_boxOk 6 ⟨2675, 2679, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_280 :
    ltS27_boxOk 6 ⟨2679, 2683, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_281 :
    ltS27_boxOk 6 ⟨2683, 2687, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_282 :
    ltS27_boxOk 6 ⟨2687, 2691, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_283 :
    ltS27_boxOk 6 ⟨2691, 2695, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_284 :
    ltS27_boxOk 6 ⟨2695, 2699, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_285 :
    ltS27_boxOk 6 ⟨2699, 2703, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_286 :
    ltS27_boxOk 6 ⟨2703, 2707, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_287 :
    ltS27_boxOk 6 ⟨2707, 2711, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_288 :
    ltS27_boxOk 6 ⟨2711, 2715, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_289 :
    ltS27_boxOk 6 ⟨2715, 2719, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_290 :
    ltS27_boxOk 6 ⟨2719, 2727, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_291 :
    ltS27_boxOk 6 ⟨2727, 2735, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_292 :
    ltS27_boxOk 6 ⟨2735, 2743, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_293 :
    ltS27_boxOk 6 ⟨2743, 2751, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_294 :
    ltS27_boxOk 6 ⟨2751, 2759, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_295 :
    ltS27_boxOk 6 ⟨2759, 2767, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_296 :
    ltS27_boxOk 6 ⟨2767, 2775, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_297 :
    ltS27_boxOk 6 ⟨2775, 2783, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_298 :
    ltS27_boxOk 6 ⟨2783, 2791, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_299 :
    ltS27_boxOk 6 ⟨2791, 2799, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_300 :
    ltS27_boxOk 6 ⟨2799, 2807, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_301 :
    ltS27_boxOk 6 ⟨2807, 2815, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_302 :
    ltS27_boxOk 6 ⟨2815, 2823, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_303 :
    ltS27_boxOk 6 ⟨2823, 2831, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_304 :
    ltS27_boxOk 6 ⟨2831, 2839, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_305 :
    ltS27_boxOk 6 ⟨2839, 2847, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_306 :
    ltS27_boxOk 6 ⟨2847, 2855, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_307 :
    ltS27_boxOk 6 ⟨2855, 2863, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_308 :
    ltS27_boxOk 6 ⟨2863, 2871, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_309 :
    ltS27_boxOk 6 ⟨2871, 2879, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_310 :
    ltS27_boxOk 6 ⟨2879, 2887, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_311 :
    ltS27_boxOk 6 ⟨2887, 2895, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_312 :
    ltS27_boxOk 6 ⟨2895, 2903, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_313 :
    ltS27_boxOk 6 ⟨2903, 2911, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_314 :
    ltS27_boxOk 6 ⟨2911, 2919, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_315 :
    ltS27_boxOk 6 ⟨2919, 2927, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_316 :
    ltS27_boxOk 6 ⟨2927, 2935, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_317 :
    ltS27_boxOk 6 ⟨2935, 2943, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_318 :
    ltS27_boxOk 6 ⟨2943, 2951, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_319 :
    ltS27_boxOk 6 ⟨2951, 2959, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_320 :
    ltS27_boxOk 6 ⟨2959, 2967, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_321 :
    ltS27_boxOk 6 ⟨2967, 2975, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_322 :
    ltS27_boxOk 6 ⟨2975, 2983, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_323 :
    ltS27_boxOk 6 ⟨2983, 2991, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_324 :
    ltS27_boxOk 6 ⟨2991, 2999, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_325 :
    ltS27_boxOk 6 ⟨2999, 3007, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_326 :
    ltS27_boxOk 6 ⟨3007, 3015, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_327 :
    ltS27_boxOk 6 ⟨3015, 3023, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_328 :
    ltS27_boxOk 6 ⟨3023, 3031, 256, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_329 :
    ltS27_boxOk 6 ⟨3031, 3047, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_330 :
    ltS27_boxOk 6 ⟨3047, 3063, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_331 :
    ltS27_boxOk 6 ⟨3063, 3079, 256, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_332 :
    ltS27_boxOk 6 ⟨3079, 3095, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_333 :
    ltS27_boxOk 6 ⟨3095, 3111, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_334 :
    ltS27_boxOk 6 ⟨3111, 3127, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_335 :
    ltS27_boxOk 6 ⟨3127, 3143, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_336 :
    ltS27_boxOk 6 ⟨3143, 3159, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_337 :
    ltS27_boxOk 6 ⟨3159, 3175, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_338 :
    ltS27_boxOk 6 ⟨3175, 3191, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_339 :
    ltS27_boxOk 6 ⟨3191, 3207, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_340 :
    ltS27_boxOk 6 ⟨3207, 3223, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_341 :
    ltS27_boxOk 6 ⟨3223, 3239, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_342 :
    ltS27_boxOk 6 ⟨3239, 3255, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_343 :
    ltS27_boxOk 6 ⟨3255, 3271, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_344 :
    ltS27_boxOk 6 ⟨3271, 3287, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_345 :
    ltS27_boxOk 6 ⟨3287, 3303, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_346 :
    ltS27_boxOk 6 ⟨3303, 3319, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_347 :
    ltS27_boxOk 6 ⟨3319, 3335, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_348 :
    ltS27_boxOk 6 ⟨3335, 3351, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_349 :
    ltS27_boxOk 6 ⟨3351, 3367, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_350 :
    ltS27_boxOk 6 ⟨3367, 3383, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_351 :
    ltS27_boxOk 6 ⟨3383, 3399, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_352 :
    ltS27_boxOk 6 ⟨3399, 3415, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_353 :
    ltS27_boxOk 6 ⟨3415, 3431, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_354 :
    ltS27_boxOk 6 ⟨3431, 3447, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_355 :
    ltS27_boxOk 6 ⟨3447, 3463, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_356 :
    ltS27_boxOk 6 ⟨3463, 3479, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_357 :
    ltS27_boxOk 6 ⟨3479, 3495, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_358 :
    ltS27_boxOk 6 ⟨3495, 3511, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_359 :
    ltS27_boxOk 6 ⟨3511, 3527, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_360 :
    ltS27_boxOk 6 ⟨3527, 3543, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_361 :
    ltS27_boxOk 6 ⟨3543, 3559, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_362 :
    ltS27_boxOk 6 ⟨3559, 3575, 256, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_363 :
    ltS27_boxOk 6 ⟨3575, 3607, 256, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_364 :
    ltS27_boxOk 6 ⟨3607, 3639, 256, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_365 :
    ltS27_boxOk 6 ⟨3639, 3671, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_366 :
    ltS27_boxOk 6 ⟨3671, 3703, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_367 :
    ltS27_boxOk 6 ⟨3703, 3735, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_368 :
    ltS27_boxOk 6 ⟨3735, 3767, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_369 :
    ltS27_boxOk 6 ⟨3767, 3799, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_370 :
    ltS27_boxOk 6 ⟨3799, 3831, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_371 :
    ltS27_boxOk 6 ⟨3831, 3863, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_372 :
    ltS27_boxOk 6 ⟨3863, 3895, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_373 :
    ltS27_boxOk 6 ⟨3895, 3927, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_374 :
    ltS27_boxOk 6 ⟨3927, 3959, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_375 :
    ltS27_boxOk 6 ⟨3959, 3991, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_376 :
    ltS27_boxOk 6 ⟨3991, 4023, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_377 :
    ltS27_boxOk 6 ⟨4023, 4055, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_378 :
    ltS27_boxOk 6 ⟨4055, 4087, 256, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_379 :
    ltS27_boxOk 6 ⟨4087, 4119, 256, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_380 :
    ltS27_boxOk 6 ⟨4119, 4151, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_381 :
    ltS27_boxOk 6 ⟨4151, 4183, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_382 :
    ltS27_boxOk 6 ⟨4183, 4215, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_383 :
    ltS27_boxOk 6 ⟨4215, 4247, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_384 :
    ltS27_boxOk 6 ⟨4247, 4279, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_385 :
    ltS27_boxOk 6 ⟨4279, 4311, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_386 :
    ltS27_boxOk 6 ⟨4311, 4343, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_387 :
    ltS27_boxOk 6 ⟨4343, 4375, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_388 :
    ltS27_boxOk 6 ⟨4375, 4407, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_389 :
    ltS27_boxOk 6 ⟨4407, 4439, 256, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_390 :
    ltS27_boxOk 6 ⟨4439, 4503, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_391 :
    ltS27_boxOk 6 ⟨4503, 4567, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_392 :
    ltS27_boxOk 6 ⟨4567, 4631, 256, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_393 :
    ltS27_boxOk 6 ⟨4631, 4695, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_394 :
    ltS27_boxOk 6 ⟨4695, 4759, 256, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_395 :
    ltS27_boxOk 6 ⟨4759, 4823, 256, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_396 :
    ltS27_boxOk 6 ⟨4823, 4887, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_397 :
    ltS27_boxOk 6 ⟨4887, 4951, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_398 :
    ltS27_boxOk 6 ⟨4951, 5015, 256, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_399 :
    ltS27_boxOk 6 ⟨5015, 5079, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_400 :
    ltS27_boxOk 6 ⟨5079, 5143, 256, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_401 :
    ltS27_boxOk 6 ⟨5143, 5207, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_402 :
    ltS27_boxOk 6 ⟨5207, 5271, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_403 :
    ltS27_boxOk 6 ⟨5271, 5335, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_404 :
    ltS27_boxOk 6 ⟨5335, 5399, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_405 :
    ltS27_boxOk 6 ⟨5399, 5463, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_406 :
    ltS27_boxOk 6 ⟨5463, 5527, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_407 :
    ltS27_boxOk 6 ⟨5527, 5591, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_408 :
    ltS27_boxOk 6 ⟨5591, 5655, 256, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_409 :
    ltS27_boxOk 6 ⟨5655, 5719, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_410 :
    ltS27_boxOk 6 ⟨5719, 5783, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_411 :
    ltS27_boxOk 6 ⟨5783, 5847, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_412 :
    ltS27_boxOk 6 ⟨5847, 5911, 256, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_413 :
    ltS27_boxOk 6 ⟨5911, 6039, 256, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_414 :
    ltS27_boxOk 6 ⟨6039, 6167, 256, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_415 :
    ltS27_boxOk 6 ⟨6167, 6295, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_416 :
    ltS27_boxOk 6 ⟨6295, 6423, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_417 :
    ltS27_boxOk 6 ⟨6423, 6551, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_418 :
    ltS27_boxOk 6 ⟨6551, 6679, 256, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_419 :
    ltS27_boxOk 6 ⟨6679, 6807, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_420 :
    ltS27_boxOk 6 ⟨6807, 6935, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_421 :
    ltS27_boxOk 6 ⟨6935, 7063, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_422 :
    ltS27_boxOk 6 ⟨7063, 7191, 256, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_423 :
    ltS27_boxOk 6 ⟨7191, 7319, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_424 :
    ltS27_boxOk 6 ⟨7319, 7447, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_425 :
    ltS27_boxOk 6 ⟨7447, 7575, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_426 :
    ltS27_boxOk 6 ⟨7575, 7703, 256, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_427 :
    ltS27_boxOk 6 ⟨7703, 7831, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_428 :
    ltS27_boxOk 6 ⟨7831, 7959, 256, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_429 :
    ltS27_boxOk 6 ⟨7959, 8087, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_430 :
    ltS27_boxOk 6 ⟨8087, 8215, 256, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_431 :
    ltS27_boxOk 6 ⟨8215, 8343, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_432 :
    ltS27_boxOk 6 ⟨8343, 8471, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_433 :
    ltS27_boxOk 6 ⟨8471, 8599, 256, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_434 :
    ltS27_boxOk 6 ⟨8599, 8855, 256, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_435 :
    ltS27_boxOk 6 ⟨8855, 9111, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_436 :
    ltS27_boxOk 6 ⟨9111, 9367, 256, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_437 :
    ltS27_boxOk 6 ⟨9367, 9623, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_438 :
    ltS27_boxOk 6 ⟨9623, 9879, 256, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_439 :
    ltS27_boxOk 6 ⟨9879, 10135, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_440 :
    ltS27_boxOk 6 ⟨10135, 10391, 256, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_441 :
    ltS27_boxOk 6 ⟨10391, 10647, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_442 :
    ltS27_boxOk 6 ⟨10647, 10903, 256, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_443 :
    ltS27_boxOk 6 ⟨10903, 11159, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_444 :
    ltS27_boxOk 6 ⟨11159, 11415, 256, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_445 :
    ltS27_boxOk 6 ⟨11415, 11671, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_446 :
    ltS27_boxOk 6 ⟨11671, 11927, 256, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_447 :
    ltS27_boxOk 6 ⟨11927, 12183, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_448 :
    ltS27_boxOk 6 ⟨12183, 12439, 256, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_449 :
    ltS27_boxOk 6 ⟨12439, 12695, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_450 :
    ltS27_boxOk 6 ⟨12695, 12951, 256, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_451 :
    ltS27_boxOk 6 ⟨12951, 13207, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_452 :
    ltS27_boxOk 6 ⟨13207, 13463, 256, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_453 :
    ltS27_boxOk 6 ⟨13463, 13719, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_454 :
    ltS27_boxOk 6 ⟨13719, 13975, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_455 :
    ltS27_boxOk 6 ⟨13975, 14487, 256, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_456 :
    ltS27_boxOk 6 ⟨28974, 29847, 512, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_457 :
    ltS27_boxOk 6 ⟨29847, 30720, 512, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS27_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      965 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      7 1 (ltS27_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_59 <|
  hr
private theorem ltS27_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      1153 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      965 128 (ltS27_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_119 <|
  hr
private theorem ltS27_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      2480 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      1153 128 (ltS27_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_179 <|
  hr
private theorem ltS27_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      2551 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      2480 256 (ltS27_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_239 <|
  hr
private theorem ltS27_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      2799 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      2551 256 (ltS27_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_299 <|
  hr
private theorem ltS27_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      3527 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      2799 256 (ltS27_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_359 <|
  hr
private theorem ltS27_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      6807 256 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      3527 256 (ltS27_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_419 <|
  hr
private theorem ltS27_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      6807 256 ltS27_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_448 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_449 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_450 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_451 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_452 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_453 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_454 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_455 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_456 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS27_sp6_457 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS27_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS27_m11 ltS27_m11Col ltS27_hsI
      6 60 1
      7 1 ltS27_sp6_boxes = true :=
  ltS27_sp6_ok_s0 <|
  ltS27_sp6_ok_s1 <|
  ltS27_sp6_ok_s2 <|
  ltS27_sp6_ok_s3 <|
  ltS27_sp6_ok_s4 <|
  ltS27_sp6_ok_s5 <|
  ltS27_sp6_ok_s6 <|
  ltS27_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
