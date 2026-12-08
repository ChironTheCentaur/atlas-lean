/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 2 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp6_0 :
    ltS24_boxOk 6 ⟨3584, 3585, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_1 :
    ltS24_boxOk 6 ⟨3585, 3586, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_2 :
    ltS24_boxOk 6 ⟨3586, 3587, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_3 :
    ltS24_boxOk 6 ⟨3587, 3588, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_4 :
    ltS24_boxOk 6 ⟨3588, 3589, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_5 :
    ltS24_boxOk 6 ⟨3589, 3590, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_6 :
    ltS24_boxOk 6 ⟨3590, 3591, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_7 :
    ltS24_boxOk 6 ⟨3591, 3592, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_8 :
    ltS24_boxOk 6 ⟨3592, 3593, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_9 :
    ltS24_boxOk 6 ⟨3593, 3594, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_10 :
    ltS24_boxOk 6 ⟨3594, 3595, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_11 :
    ltS24_boxOk 6 ⟨3595, 3596, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_12 :
    ltS24_boxOk 6 ⟨1798, 1799, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_13 :
    ltS24_boxOk 6 ⟨1799, 1800, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_14 :
    ltS24_boxOk 6 ⟨1800, 1801, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_15 :
    ltS24_boxOk 6 ⟨1801, 1802, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_16 :
    ltS24_boxOk 6 ⟨1802, 1803, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_17 :
    ltS24_boxOk 6 ⟨1803, 1804, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_18 :
    ltS24_boxOk 6 ⟨1804, 1805, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_19 :
    ltS24_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_20 :
    ltS24_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_21 :
    ltS24_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_22 :
    ltS24_boxOk 6 ⟨904, 905, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_23 :
    ltS24_boxOk 6 ⟨905, 906, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_24 :
    ltS24_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_25 :
    ltS24_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_26 :
    ltS24_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_27 :
    ltS24_boxOk 6 ⟨909, 910, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_28 :
    ltS24_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_29 :
    ltS24_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_30 :
    ltS24_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_31 :
    ltS24_boxOk 6 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_32 :
    ltS24_boxOk 6 ⟨914, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_33 :
    ltS24_boxOk 6 ⟨915, 916, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_34 :
    ltS24_boxOk 6 ⟨916, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_35 :
    ltS24_boxOk 6 ⟨917, 919, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_36 :
    ltS24_boxOk 6 ⟨919, 921, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_37 :
    ltS24_boxOk 6 ⟨921, 923, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_38 :
    ltS24_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_39 :
    ltS24_boxOk 6 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_40 :
    ltS24_boxOk 6 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_41 :
    ltS24_boxOk 6 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_42 :
    ltS24_boxOk 6 ⟨931, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_43 :
    ltS24_boxOk 6 ⟨933, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_44 :
    ltS24_boxOk 6 ⟨935, 937, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_45 :
    ltS24_boxOk 6 ⟨937, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_46 :
    ltS24_boxOk 6 ⟨939, 941, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_47 :
    ltS24_boxOk 6 ⟨941, 943, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_48 :
    ltS24_boxOk 6 ⟨943, 945, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_49 :
    ltS24_boxOk 6 ⟨945, 947, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_50 :
    ltS24_boxOk 6 ⟨947, 949, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_51 :
    ltS24_boxOk 6 ⟨949, 951, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_52 :
    ltS24_boxOk 6 ⟨951, 953, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_53 :
    ltS24_boxOk 6 ⟨953, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_54 :
    ltS24_boxOk 6 ⟨955, 957, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_55 :
    ltS24_boxOk 6 ⟨957, 959, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_56 :
    ltS24_boxOk 6 ⟨959, 961, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_57 :
    ltS24_boxOk 6 ⟨961, 963, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_58 :
    ltS24_boxOk 6 ⟨963, 965, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_59 :
    ltS24_boxOk 6 ⟨965, 967, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_60 :
    ltS24_boxOk 6 ⟨967, 969, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_61 :
    ltS24_boxOk 6 ⟨969, 971, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_62 :
    ltS24_boxOk 6 ⟨971, 973, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_63 :
    ltS24_boxOk 6 ⟨973, 975, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_64 :
    ltS24_boxOk 6 ⟨975, 979, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_65 :
    ltS24_boxOk 6 ⟨979, 983, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_66 :
    ltS24_boxOk 6 ⟨983, 987, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_67 :
    ltS24_boxOk 6 ⟨987, 991, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_68 :
    ltS24_boxOk 6 ⟨991, 995, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_69 :
    ltS24_boxOk 6 ⟨995, 999, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_70 :
    ltS24_boxOk 6 ⟨999, 1003, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_71 :
    ltS24_boxOk 6 ⟨1003, 1007, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_72 :
    ltS24_boxOk 6 ⟨1007, 1011, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_73 :
    ltS24_boxOk 6 ⟨1011, 1015, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_74 :
    ltS24_boxOk 6 ⟨1015, 1019, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_75 :
    ltS24_boxOk 6 ⟨1019, 1023, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_76 :
    ltS24_boxOk 6 ⟨1023, 1027, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_77 :
    ltS24_boxOk 6 ⟨1027, 1031, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_78 :
    ltS24_boxOk 6 ⟨1031, 1035, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_79 :
    ltS24_boxOk 6 ⟨1035, 1039, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_80 :
    ltS24_boxOk 6 ⟨1039, 1043, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_81 :
    ltS24_boxOk 6 ⟨1043, 1047, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_82 :
    ltS24_boxOk 6 ⟨1047, 1051, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_83 :
    ltS24_boxOk 6 ⟨1051, 1055, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_84 :
    ltS24_boxOk 6 ⟨1055, 1059, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_85 :
    ltS24_boxOk 6 ⟨1059, 1063, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_86 :
    ltS24_boxOk 6 ⟨1063, 1067, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_87 :
    ltS24_boxOk 6 ⟨1067, 1071, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_88 :
    ltS24_boxOk 6 ⟨1071, 1075, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_89 :
    ltS24_boxOk 6 ⟨1075, 1079, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_90 :
    ltS24_boxOk 6 ⟨1079, 1083, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_91 :
    ltS24_boxOk 6 ⟨1083, 1087, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_92 :
    ltS24_boxOk 6 ⟨1087, 1091, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_93 :
    ltS24_boxOk 6 ⟨1091, 1095, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_94 :
    ltS24_boxOk 6 ⟨1095, 1099, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_95 :
    ltS24_boxOk 6 ⟨1099, 1103, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_96 :
    ltS24_boxOk 6 ⟨1103, 1107, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_97 :
    ltS24_boxOk 6 ⟨1107, 1111, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_98 :
    ltS24_boxOk 6 ⟨1111, 1113, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_99 :
    ltS24_boxOk 6 ⟨1113, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_100 :
    ltS24_boxOk 6 ⟨1115, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_101 :
    ltS24_boxOk 6 ⟨1117, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_102 :
    ltS24_boxOk 6 ⟨1119, 1121, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_103 :
    ltS24_boxOk 6 ⟨1121, 1123, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_104 :
    ltS24_boxOk 6 ⟨1123, 1125, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_105 :
    ltS24_boxOk 6 ⟨1125, 1127, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_106 :
    ltS24_boxOk 6 ⟨1127, 1129, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_107 :
    ltS24_boxOk 6 ⟨1129, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_108 :
    ltS24_boxOk 6 ⟨1131, 1133, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_109 :
    ltS24_boxOk 6 ⟨1133, 1135, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_110 :
    ltS24_boxOk 6 ⟨1135, 1137, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_111 :
    ltS24_boxOk 6 ⟨1137, 1139, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_112 :
    ltS24_boxOk 6 ⟨1139, 1141, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_113 :
    ltS24_boxOk 6 ⟨1141, 1143, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_114 :
    ltS24_boxOk 6 ⟨1143, 1145, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_115 :
    ltS24_boxOk 6 ⟨1145, 1147, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_116 :
    ltS24_boxOk 6 ⟨1147, 1149, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_117 :
    ltS24_boxOk 6 ⟨1149, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_118 :
    ltS24_boxOk 6 ⟨1151, 1153, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_119 :
    ltS24_boxOk 6 ⟨1153, 1155, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_120 :
    ltS24_boxOk 6 ⟨1155, 1157, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_121 :
    ltS24_boxOk 6 ⟨1157, 1159, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_122 :
    ltS24_boxOk 6 ⟨1159, 1161, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_123 :
    ltS24_boxOk 6 ⟨1161, 1163, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_124 :
    ltS24_boxOk 6 ⟨1163, 1165, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_125 :
    ltS24_boxOk 6 ⟨1165, 1167, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_126 :
    ltS24_boxOk 6 ⟨1167, 1169, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_127 :
    ltS24_boxOk 6 ⟨1169, 1171, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_128 :
    ltS24_boxOk 6 ⟨1171, 1173, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_129 :
    ltS24_boxOk 6 ⟨1173, 1175, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_130 :
    ltS24_boxOk 6 ⟨1175, 1177, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_131 :
    ltS24_boxOk 6 ⟨1177, 1179, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_132 :
    ltS24_boxOk 6 ⟨1179, 1181, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_133 :
    ltS24_boxOk 6 ⟨1181, 1183, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_134 :
    ltS24_boxOk 6 ⟨1183, 1185, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_135 :
    ltS24_boxOk 6 ⟨1185, 1187, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_136 :
    ltS24_boxOk 6 ⟨1187, 1189, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_137 :
    ltS24_boxOk 6 ⟨1189, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_138 :
    ltS24_boxOk 6 ⟨1191, 1193, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_139 :
    ltS24_boxOk 6 ⟨1193, 1195, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_140 :
    ltS24_boxOk 6 ⟨1195, 1197, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_141 :
    ltS24_boxOk 6 ⟨1197, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_142 :
    ltS24_boxOk 6 ⟨1199, 1201, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_143 :
    ltS24_boxOk 6 ⟨1201, 1203, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_144 :
    ltS24_boxOk 6 ⟨1203, 1205, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_145 :
    ltS24_boxOk 6 ⟨1205, 1207, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_146 :
    ltS24_boxOk 6 ⟨1207, 1209, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_147 :
    ltS24_boxOk 6 ⟨1209, 1210, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_148 :
    ltS24_boxOk 6 ⟨1210, 1211, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_149 :
    ltS24_boxOk 6 ⟨1211, 1212, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_150 :
    ltS24_boxOk 6 ⟨1212, 1213, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_151 :
    ltS24_boxOk 6 ⟨1213, 1214, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_152 :
    ltS24_boxOk 6 ⟨1214, 1215, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_153 :
    ltS24_boxOk 6 ⟨1215, 1216, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_154 :
    ltS24_boxOk 6 ⟨1216, 1217, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_155 :
    ltS24_boxOk 6 ⟨1217, 1218, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_156 :
    ltS24_boxOk 6 ⟨1218, 1219, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_157 :
    ltS24_boxOk 6 ⟨1219, 1220, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_158 :
    ltS24_boxOk 6 ⟨1220, 1221, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_159 :
    ltS24_boxOk 6 ⟨1221, 1222, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_160 :
    ltS24_boxOk 6 ⟨1222, 1223, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_161 :
    ltS24_boxOk 6 ⟨1223, 1224, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_162 :
    ltS24_boxOk 6 ⟨1224, 1225, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_163 :
    ltS24_boxOk 6 ⟨1225, 1226, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_164 :
    ltS24_boxOk 6 ⟨1226, 1227, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_165 :
    ltS24_boxOk 6 ⟨1227, 1228, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_166 :
    ltS24_boxOk 6 ⟨1228, 1229, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_167 :
    ltS24_boxOk 6 ⟨1229, 1230, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_168 :
    ltS24_boxOk 6 ⟨1230, 1231, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_169 :
    ltS24_boxOk 6 ⟨1231, 1232, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_170 :
    ltS24_boxOk 6 ⟨1232, 1233, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_171 :
    ltS24_boxOk 6 ⟨1233, 1234, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_172 :
    ltS24_boxOk 6 ⟨1234, 1235, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_173 :
    ltS24_boxOk 6 ⟨1235, 1236, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_174 :
    ltS24_boxOk 6 ⟨1236, 1237, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_175 :
    ltS24_boxOk 6 ⟨1237, 1238, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_176 :
    ltS24_boxOk 6 ⟨1238, 1239, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_177 :
    ltS24_boxOk 6 ⟨1239, 1240, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_178 :
    ltS24_boxOk 6 ⟨1240, 1241, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_179 :
    ltS24_boxOk 6 ⟨1241, 1242, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_180 :
    ltS24_boxOk 6 ⟨2484, 2485, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_181 :
    ltS24_boxOk 6 ⟨2485, 2486, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_182 :
    ltS24_boxOk 6 ⟨2486, 2487, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_183 :
    ltS24_boxOk 6 ⟨2487, 2488, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_184 :
    ltS24_boxOk 6 ⟨2488, 2489, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_185 :
    ltS24_boxOk 6 ⟨2489, 2490, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_186 :
    ltS24_boxOk 6 ⟨2490, 2491, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_187 :
    ltS24_boxOk 6 ⟨2491, 2492, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_188 :
    ltS24_boxOk 6 ⟨2492, 2493, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_189 :
    ltS24_boxOk 6 ⟨2493, 2494, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_190 :
    ltS24_boxOk 6 ⟨2494, 2495, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_191 :
    ltS24_boxOk 6 ⟨2495, 2496, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_192 :
    ltS24_boxOk 6 ⟨2496, 2497, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_193 :
    ltS24_boxOk 6 ⟨2497, 2498, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_194 :
    ltS24_boxOk 6 ⟨2498, 2499, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_195 :
    ltS24_boxOk 6 ⟨2499, 2500, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_196 :
    ltS24_boxOk 6 ⟨2500, 2501, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_197 :
    ltS24_boxOk 6 ⟨2501, 2502, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_198 :
    ltS24_boxOk 6 ⟨2502, 2503, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_199 :
    ltS24_boxOk 6 ⟨2503, 2504, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_200 :
    ltS24_boxOk 6 ⟨2504, 2505, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_201 :
    ltS24_boxOk 6 ⟨2505, 2506, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_202 :
    ltS24_boxOk 6 ⟨2506, 2507, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_203 :
    ltS24_boxOk 6 ⟨2507, 2508, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_204 :
    ltS24_boxOk 6 ⟨2508, 2509, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_205 :
    ltS24_boxOk 6 ⟨2509, 2510, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_206 :
    ltS24_boxOk 6 ⟨2510, 2511, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_207 :
    ltS24_boxOk 6 ⟨2511, 2512, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_208 :
    ltS24_boxOk 6 ⟨2512, 2513, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_209 :
    ltS24_boxOk 6 ⟨2513, 2514, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_210 :
    ltS24_boxOk 6 ⟨2514, 2515, 256, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_211 :
    ltS24_boxOk 6 ⟨2515, 2516, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_212 :
    ltS24_boxOk 6 ⟨2516, 2517, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_213 :
    ltS24_boxOk 6 ⟨2517, 2518, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_214 :
    ltS24_boxOk 6 ⟨2518, 2519, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_215 :
    ltS24_boxOk 6 ⟨2519, 2520, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_216 :
    ltS24_boxOk 6 ⟨2520, 2521, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_217 :
    ltS24_boxOk 6 ⟨2521, 2522, 256, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_218 :
    ltS24_boxOk 6 ⟨1261, 1262, 128, 26, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_219 :
    ltS24_boxOk 6 ⟨1262, 1263, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_220 :
    ltS24_boxOk 6 ⟨1263, 1264, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_221 :
    ltS24_boxOk 6 ⟨1264, 1265, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_222 :
    ltS24_boxOk 6 ⟨1265, 1266, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_223 :
    ltS24_boxOk 6 ⟨1266, 1267, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_224 :
    ltS24_boxOk 6 ⟨1267, 1268, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_225 :
    ltS24_boxOk 6 ⟨1268, 1269, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_226 :
    ltS24_boxOk 6 ⟨1269, 1270, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_227 :
    ltS24_boxOk 6 ⟨1270, 1271, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_228 :
    ltS24_boxOk 6 ⟨1271, 1272, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_229 :
    ltS24_boxOk 6 ⟨1272, 1273, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_230 :
    ltS24_boxOk 6 ⟨1273, 1274, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_231 :
    ltS24_boxOk 6 ⟨1274, 1275, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_232 :
    ltS24_boxOk 6 ⟨1275, 1276, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_233 :
    ltS24_boxOk 6 ⟨1276, 1277, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_234 :
    ltS24_boxOk 6 ⟨1277, 1278, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_235 :
    ltS24_boxOk 6 ⟨1278, 1279, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_236 :
    ltS24_boxOk 6 ⟨1279, 1280, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_237 :
    ltS24_boxOk 6 ⟨1280, 1281, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_238 :
    ltS24_boxOk 6 ⟨1281, 1282, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_239 :
    ltS24_boxOk 6 ⟨1282, 1283, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_240 :
    ltS24_boxOk 6 ⟨1283, 1284, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_241 :
    ltS24_boxOk 6 ⟨1284, 1285, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_242 :
    ltS24_boxOk 6 ⟨1285, 1286, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_243 :
    ltS24_boxOk 6 ⟨1286, 1287, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_244 :
    ltS24_boxOk 6 ⟨1287, 1288, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_245 :
    ltS24_boxOk 6 ⟨1288, 1289, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_246 :
    ltS24_boxOk 6 ⟨1289, 1290, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_247 :
    ltS24_boxOk 6 ⟨645, 646, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_248 :
    ltS24_boxOk 6 ⟨646, 647, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_249 :
    ltS24_boxOk 6 ⟨647, 648, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_250 :
    ltS24_boxOk 6 ⟨648, 649, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_251 :
    ltS24_boxOk 6 ⟨649, 650, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_252 :
    ltS24_boxOk 6 ⟨650, 651, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_253 :
    ltS24_boxOk 6 ⟨651, 652, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_254 :
    ltS24_boxOk 6 ⟨652, 653, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_255 :
    ltS24_boxOk 6 ⟨653, 654, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_256 :
    ltS24_boxOk 6 ⟨654, 655, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_257 :
    ltS24_boxOk 6 ⟨655, 656, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_258 :
    ltS24_boxOk 6 ⟨656, 657, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_259 :
    ltS24_boxOk 6 ⟨657, 658, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_260 :
    ltS24_boxOk 6 ⟨658, 659, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_261 :
    ltS24_boxOk 6 ⟨659, 660, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_262 :
    ltS24_boxOk 6 ⟨660, 661, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_263 :
    ltS24_boxOk 6 ⟨661, 662, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_264 :
    ltS24_boxOk 6 ⟨662, 663, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_265 :
    ltS24_boxOk 6 ⟨663, 664, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_266 :
    ltS24_boxOk 6 ⟨664, 665, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_267 :
    ltS24_boxOk 6 ⟨665, 666, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_268 :
    ltS24_boxOk 6 ⟨666, 667, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_269 :
    ltS24_boxOk 6 ⟨667, 668, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_270 :
    ltS24_boxOk 6 ⟨668, 669, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_271 :
    ltS24_boxOk 6 ⟨669, 670, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_272 :
    ltS24_boxOk 6 ⟨670, 671, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_273 :
    ltS24_boxOk 6 ⟨671, 672, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_274 :
    ltS24_boxOk 6 ⟨672, 673, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_275 :
    ltS24_boxOk 6 ⟨673, 674, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_276 :
    ltS24_boxOk 6 ⟨674, 675, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_277 :
    ltS24_boxOk 6 ⟨675, 676, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_278 :
    ltS24_boxOk 6 ⟨676, 677, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_279 :
    ltS24_boxOk 6 ⟨677, 678, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_280 :
    ltS24_boxOk 6 ⟨678, 679, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_281 :
    ltS24_boxOk 6 ⟨679, 681, 64, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_282 :
    ltS24_boxOk 6 ⟨681, 683, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_283 :
    ltS24_boxOk 6 ⟨683, 685, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_284 :
    ltS24_boxOk 6 ⟨685, 687, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_285 :
    ltS24_boxOk 6 ⟨687, 689, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_286 :
    ltS24_boxOk 6 ⟨689, 691, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_287 :
    ltS24_boxOk 6 ⟨691, 693, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_288 :
    ltS24_boxOk 6 ⟨693, 695, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_289 :
    ltS24_boxOk 6 ⟨695, 697, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_290 :
    ltS24_boxOk 6 ⟨697, 699, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_291 :
    ltS24_boxOk 6 ⟨699, 701, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_292 :
    ltS24_boxOk 6 ⟨701, 703, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_293 :
    ltS24_boxOk 6 ⟨703, 705, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_294 :
    ltS24_boxOk 6 ⟨705, 707, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_295 :
    ltS24_boxOk 6 ⟨707, 709, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_296 :
    ltS24_boxOk 6 ⟨709, 711, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_297 :
    ltS24_boxOk 6 ⟨711, 713, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_298 :
    ltS24_boxOk 6 ⟨713, 715, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_299 :
    ltS24_boxOk 6 ⟨715, 717, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_300 :
    ltS24_boxOk 6 ⟨717, 719, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_301 :
    ltS24_boxOk 6 ⟨719, 721, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_302 :
    ltS24_boxOk 6 ⟨721, 723, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_303 :
    ltS24_boxOk 6 ⟨723, 725, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_304 :
    ltS24_boxOk 6 ⟨725, 727, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_305 :
    ltS24_boxOk 6 ⟨727, 729, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_306 :
    ltS24_boxOk 6 ⟨729, 731, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_307 :
    ltS24_boxOk 6 ⟨731, 733, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_308 :
    ltS24_boxOk 6 ⟨733, 735, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_309 :
    ltS24_boxOk 6 ⟨735, 737, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_310 :
    ltS24_boxOk 6 ⟨737, 739, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_311 :
    ltS24_boxOk 6 ⟨739, 741, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_312 :
    ltS24_boxOk 6 ⟨741, 743, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_313 :
    ltS24_boxOk 6 ⟨743, 745, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_314 :
    ltS24_boxOk 6 ⟨745, 747, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_315 :
    ltS24_boxOk 6 ⟨747, 749, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_316 :
    ltS24_boxOk 6 ⟨749, 751, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_317 :
    ltS24_boxOk 6 ⟨751, 753, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_318 :
    ltS24_boxOk 6 ⟨753, 755, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_319 :
    ltS24_boxOk 6 ⟨755, 757, 64, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_320 :
    ltS24_boxOk 6 ⟨757, 761, 64, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_321 :
    ltS24_boxOk 6 ⟨761, 765, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_322 :
    ltS24_boxOk 6 ⟨765, 769, 64, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_323 :
    ltS24_boxOk 6 ⟨769, 773, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_324 :
    ltS24_boxOk 6 ⟨773, 777, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_325 :
    ltS24_boxOk 6 ⟨777, 781, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_326 :
    ltS24_boxOk 6 ⟨781, 785, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_327 :
    ltS24_boxOk 6 ⟨785, 789, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_328 :
    ltS24_boxOk 6 ⟨789, 793, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_329 :
    ltS24_boxOk 6 ⟨793, 797, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_330 :
    ltS24_boxOk 6 ⟨797, 801, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_331 :
    ltS24_boxOk 6 ⟨801, 805, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_332 :
    ltS24_boxOk 6 ⟨805, 809, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_333 :
    ltS24_boxOk 6 ⟨809, 813, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_334 :
    ltS24_boxOk 6 ⟨813, 817, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_335 :
    ltS24_boxOk 6 ⟨817, 821, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_336 :
    ltS24_boxOk 6 ⟨821, 825, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_337 :
    ltS24_boxOk 6 ⟨825, 829, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_338 :
    ltS24_boxOk 6 ⟨829, 833, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_339 :
    ltS24_boxOk 6 ⟨833, 837, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_340 :
    ltS24_boxOk 6 ⟨837, 841, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_341 :
    ltS24_boxOk 6 ⟨841, 845, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_342 :
    ltS24_boxOk 6 ⟨845, 849, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_343 :
    ltS24_boxOk 6 ⟨849, 853, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_344 :
    ltS24_boxOk 6 ⟨853, 857, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_345 :
    ltS24_boxOk 6 ⟨857, 861, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_346 :
    ltS24_boxOk 6 ⟨861, 865, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_347 :
    ltS24_boxOk 6 ⟨865, 869, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_348 :
    ltS24_boxOk 6 ⟨869, 873, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_349 :
    ltS24_boxOk 6 ⟨873, 877, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_350 :
    ltS24_boxOk 6 ⟨877, 881, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_351 :
    ltS24_boxOk 6 ⟨881, 885, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_352 :
    ltS24_boxOk 6 ⟨885, 889, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_353 :
    ltS24_boxOk 6 ⟨889, 893, 64, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_354 :
    ltS24_boxOk 6 ⟨893, 901, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_355 :
    ltS24_boxOk 6 ⟨901, 909, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_356 :
    ltS24_boxOk 6 ⟨909, 917, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_357 :
    ltS24_boxOk 6 ⟨917, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_358 :
    ltS24_boxOk 6 ⟨925, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_359 :
    ltS24_boxOk 6 ⟨933, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_360 :
    ltS24_boxOk 6 ⟨941, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_361 :
    ltS24_boxOk 6 ⟨949, 957, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_362 :
    ltS24_boxOk 6 ⟨957, 965, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_363 :
    ltS24_boxOk 6 ⟨965, 973, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_364 :
    ltS24_boxOk 6 ⟨973, 981, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_365 :
    ltS24_boxOk 6 ⟨981, 989, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_366 :
    ltS24_boxOk 6 ⟨989, 997, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_367 :
    ltS24_boxOk 6 ⟨997, 1005, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_368 :
    ltS24_boxOk 6 ⟨1005, 1013, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_369 :
    ltS24_boxOk 6 ⟨1013, 1021, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_370 :
    ltS24_boxOk 6 ⟨1021, 1029, 64, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_371 :
    ltS24_boxOk 6 ⟨1029, 1037, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_372 :
    ltS24_boxOk 6 ⟨1037, 1045, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_373 :
    ltS24_boxOk 6 ⟨1045, 1053, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_374 :
    ltS24_boxOk 6 ⟨1053, 1061, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_375 :
    ltS24_boxOk 6 ⟨1061, 1069, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_376 :
    ltS24_boxOk 6 ⟨1069, 1077, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_377 :
    ltS24_boxOk 6 ⟨1077, 1085, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_378 :
    ltS24_boxOk 6 ⟨1085, 1093, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_379 :
    ltS24_boxOk 6 ⟨1093, 1101, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_380 :
    ltS24_boxOk 6 ⟨1101, 1109, 64, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_381 :
    ltS24_boxOk 6 ⟨1109, 1125, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_382 :
    ltS24_boxOk 6 ⟨1125, 1141, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_383 :
    ltS24_boxOk 6 ⟨1141, 1157, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_384 :
    ltS24_boxOk 6 ⟨1157, 1173, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_385 :
    ltS24_boxOk 6 ⟨1173, 1189, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_386 :
    ltS24_boxOk 6 ⟨1189, 1205, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_387 :
    ltS24_boxOk 6 ⟨1205, 1221, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_388 :
    ltS24_boxOk 6 ⟨1221, 1237, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_389 :
    ltS24_boxOk 6 ⟨1237, 1253, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_390 :
    ltS24_boxOk 6 ⟨1253, 1269, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_391 :
    ltS24_boxOk 6 ⟨1269, 1285, 64, 21, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_392 :
    ltS24_boxOk 6 ⟨1285, 1301, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_393 :
    ltS24_boxOk 6 ⟨1301, 1317, 64, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_394 :
    ltS24_boxOk 6 ⟨1317, 1333, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_395 :
    ltS24_boxOk 6 ⟨1333, 1349, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_396 :
    ltS24_boxOk 6 ⟨1349, 1365, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_397 :
    ltS24_boxOk 6 ⟨1365, 1381, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_398 :
    ltS24_boxOk 6 ⟨1381, 1397, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_399 :
    ltS24_boxOk 6 ⟨1397, 1413, 64, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_400 :
    ltS24_boxOk 6 ⟨1413, 1429, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_401 :
    ltS24_boxOk 6 ⟨1429, 1445, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_402 :
    ltS24_boxOk 6 ⟨1445, 1461, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_403 :
    ltS24_boxOk 6 ⟨1461, 1477, 64, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_404 :
    ltS24_boxOk 6 ⟨1477, 1509, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_405 :
    ltS24_boxOk 6 ⟨1509, 1541, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_406 :
    ltS24_boxOk 6 ⟨1541, 1573, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_407 :
    ltS24_boxOk 6 ⟨1573, 1605, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_408 :
    ltS24_boxOk 6 ⟨1605, 1637, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_409 :
    ltS24_boxOk 6 ⟨1637, 1669, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_410 :
    ltS24_boxOk 6 ⟨1669, 1701, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_411 :
    ltS24_boxOk 6 ⟨1701, 1733, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_412 :
    ltS24_boxOk 6 ⟨1733, 1765, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_413 :
    ltS24_boxOk 6 ⟨1765, 1797, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_414 :
    ltS24_boxOk 6 ⟨1797, 1829, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_415 :
    ltS24_boxOk 6 ⟨1829, 1861, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_416 :
    ltS24_boxOk 6 ⟨1861, 1893, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_417 :
    ltS24_boxOk 6 ⟨1893, 1925, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_418 :
    ltS24_boxOk 6 ⟨1925, 1957, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_419 :
    ltS24_boxOk 6 ⟨1957, 1989, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_420 :
    ltS24_boxOk 6 ⟨1989, 2021, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_421 :
    ltS24_boxOk 6 ⟨2021, 2053, 64, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_422 :
    ltS24_boxOk 6 ⟨2053, 2085, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_423 :
    ltS24_boxOk 6 ⟨2085, 2117, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_424 :
    ltS24_boxOk 6 ⟨2117, 2149, 64, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_425 :
    ltS24_boxOk 6 ⟨2149, 2213, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_426 :
    ltS24_boxOk 6 ⟨2213, 2277, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_427 :
    ltS24_boxOk 6 ⟨2277, 2341, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_428 :
    ltS24_boxOk 6 ⟨2341, 2405, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_429 :
    ltS24_boxOk 6 ⟨2405, 2469, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_430 :
    ltS24_boxOk 6 ⟨2469, 2533, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_431 :
    ltS24_boxOk 6 ⟨2533, 2597, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_432 :
    ltS24_boxOk 6 ⟨2597, 2661, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_433 :
    ltS24_boxOk 6 ⟨2661, 2725, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_434 :
    ltS24_boxOk 6 ⟨2725, 2789, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_435 :
    ltS24_boxOk 6 ⟨2789, 2853, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_436 :
    ltS24_boxOk 6 ⟨2853, 2917, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_437 :
    ltS24_boxOk 6 ⟨2917, 2981, 64, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_438 :
    ltS24_boxOk 6 ⟨2981, 3045, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_439 :
    ltS24_boxOk 6 ⟨3045, 3109, 64, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_440 :
    ltS24_boxOk 6 ⟨3109, 3173, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_441 :
    ltS24_boxOk 6 ⟨3173, 3237, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_442 :
    ltS24_boxOk 6 ⟨3237, 3301, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_443 :
    ltS24_boxOk 6 ⟨3301, 3365, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_444 :
    ltS24_boxOk 6 ⟨3365, 3429, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_445 :
    ltS24_boxOk 6 ⟨3429, 3493, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_446 :
    ltS24_boxOk 6 ⟨3493, 3621, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_447 :
    ltS24_boxOk 6 ⟨7242, 7461, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_448 :
    ltS24_boxOk 6 ⟨7461, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      967 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      7 1 (ltS24_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_59 <|
  hr
private theorem ltS24_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1155 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      967 128 (ltS24_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_119 <|
  hr
private theorem ltS24_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1242 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1155 128 (ltS24_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_179 <|
  hr
private theorem ltS24_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1283 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1242 128 (ltS24_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_239 <|
  hr
private theorem ltS24_sp6_ok_s4 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      717 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1283 128 (ltS24_sp6_boxes_c4 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_266 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_267 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_268 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_269 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_270 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_271 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_272 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_273 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_274 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_275 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_276 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_277 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_278 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_279 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_280 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_281 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_282 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_283 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_284 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_285 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_286 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_287 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_288 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_289 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_290 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_291 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_292 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_293 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_294 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_295 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_296 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_297 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_298 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_299 <|
  hr
private theorem ltS24_sp6_ok_s5 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      941 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      717 64 (ltS24_sp6_boxes_c5 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_300 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_301 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_302 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_303 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_304 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_305 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_306 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_307 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_308 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_309 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_310 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_311 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_312 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_313 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_314 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_315 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_316 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_317 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_318 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_319 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_320 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_321 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_322 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_323 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_324 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_325 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_326 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_327 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_328 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_329 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_330 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_331 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_332 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_333 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_334 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_335 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_336 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_337 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_338 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_339 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_340 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_341 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_342 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_343 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_344 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_345 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_346 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_347 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_348 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_349 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_350 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_351 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_352 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_353 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_354 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_355 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_356 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_357 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_358 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_359 <|
  hr
private theorem ltS24_sp6_ok_s6 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1989 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      941 64 (ltS24_sp6_boxes_c6 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_360 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_361 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_362 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_363 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_364 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_365 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_366 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_367 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_368 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_369 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_370 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_371 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_372 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_373 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_374 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_375 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_376 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_377 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_378 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_379 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_380 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_381 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_382 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_383 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_384 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_385 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_386 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_387 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_388 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_389 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_390 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_391 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_392 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_393 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_394 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_395 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_396 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_397 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_398 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_399 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_400 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_401 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_402 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_403 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_404 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_405 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_406 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_407 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_408 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_409 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_410 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_411 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_412 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_413 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_414 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_415 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_416 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_417 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_418 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_419 <|
  hr
private theorem ltS24_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      1989 64 ltS24_sp6_boxes_c7 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_420 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_421 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_422 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_423 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_424 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_425 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_426 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_427 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_428 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_429 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_430 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_431 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_432 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_433 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_434 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_435 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_436 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_437 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_438 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_439 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_440 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_441 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_442 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_443 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_444 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_445 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_446 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_447 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp6_448 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      6 60 1
      7 1 ltS24_sp6_boxes = true :=
  ltS24_sp6_ok_s0 <|
  ltS24_sp6_ok_s1 <|
  ltS24_sp6_ok_s2 <|
  ltS24_sp6_ok_s3 <|
  ltS24_sp6_ok_s4 <|
  ltS24_sp6_ok_s5 <|
  ltS24_sp6_ok_s6 <|
  ltS24_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
