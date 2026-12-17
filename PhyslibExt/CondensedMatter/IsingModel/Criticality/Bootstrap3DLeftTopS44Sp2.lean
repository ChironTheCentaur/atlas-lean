/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS44Core

/-!
# Single Spin Chunk 2 for `[0.51185, 0.51200] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS44` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS44_sp6_0 :
    ltS44_boxOk 6 ⟨1792, 1793, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_1 :
    ltS44_boxOk 6 ⟨1793, 1794, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_2 :
    ltS44_boxOk 6 ⟨1794, 1795, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_3 :
    ltS44_boxOk 6 ⟨3590, 3591, 512, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_4 :
    ltS44_boxOk 6 ⟨3591, 3592, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_5 :
    ltS44_boxOk 6 ⟨3592, 3593, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_6 :
    ltS44_boxOk 6 ⟨3593, 3594, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_7 :
    ltS44_boxOk 6 ⟨3594, 3595, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_8 :
    ltS44_boxOk 6 ⟨3595, 3596, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_9 :
    ltS44_boxOk 6 ⟨7192, 7193, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_10 :
    ltS44_boxOk 6 ⟨7193, 7194, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_11 :
    ltS44_boxOk 6 ⟨7194, 7195, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_12 :
    ltS44_boxOk 6 ⟨7195, 7196, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_13 :
    ltS44_boxOk 6 ⟨7196, 7197, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_14 :
    ltS44_boxOk 6 ⟨7197, 7198, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_15 :
    ltS44_boxOk 6 ⟨7198, 7199, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_16 :
    ltS44_boxOk 6 ⟨7199, 7200, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_17 :
    ltS44_boxOk 6 ⟨7200, 7201, 1024, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_18 :
    ltS44_boxOk 6 ⟨7201, 7202, 1024, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_19 :
    ltS44_boxOk 6 ⟨3601, 3602, 512, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_20 :
    ltS44_boxOk 6 ⟨3602, 3603, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_21 :
    ltS44_boxOk 6 ⟨3603, 3604, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_22 :
    ltS44_boxOk 6 ⟨3604, 3605, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_23 :
    ltS44_boxOk 6 ⟨3605, 3606, 512, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_24 :
    ltS44_boxOk 6 ⟨1803, 1804, 256, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_25 :
    ltS44_boxOk 6 ⟨1804, 1805, 256, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_26 :
    ltS44_boxOk 6 ⟨1805, 1806, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_27 :
    ltS44_boxOk 6 ⟨1806, 1807, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_28 :
    ltS44_boxOk 6 ⟨1807, 1808, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_29 :
    ltS44_boxOk 6 ⟨1808, 1809, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_30 :
    ltS44_boxOk 6 ⟨1809, 1810, 256, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_31 :
    ltS44_boxOk 6 ⟨905, 906, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_32 :
    ltS44_boxOk 6 ⟨906, 907, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_33 :
    ltS44_boxOk 6 ⟨907, 908, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_34 :
    ltS44_boxOk 6 ⟨908, 909, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_35 :
    ltS44_boxOk 6 ⟨909, 910, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_36 :
    ltS44_boxOk 6 ⟨910, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_37 :
    ltS44_boxOk 6 ⟨911, 912, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_38 :
    ltS44_boxOk 6 ⟨912, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_39 :
    ltS44_boxOk 6 ⟨913, 914, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_40 :
    ltS44_boxOk 6 ⟨914, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_41 :
    ltS44_boxOk 6 ⟨915, 917, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_42 :
    ltS44_boxOk 6 ⟨917, 919, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_43 :
    ltS44_boxOk 6 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_44 :
    ltS44_boxOk 6 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_45 :
    ltS44_boxOk 6 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_46 :
    ltS44_boxOk 6 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_47 :
    ltS44_boxOk 6 ⟨927, 929, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_48 :
    ltS44_boxOk 6 ⟨929, 931, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_49 :
    ltS44_boxOk 6 ⟨931, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_50 :
    ltS44_boxOk 6 ⟨933, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_51 :
    ltS44_boxOk 6 ⟨935, 937, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_52 :
    ltS44_boxOk 6 ⟨937, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_53 :
    ltS44_boxOk 6 ⟨939, 941, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_54 :
    ltS44_boxOk 6 ⟨941, 943, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_55 :
    ltS44_boxOk 6 ⟨943, 945, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_56 :
    ltS44_boxOk 6 ⟨945, 947, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_57 :
    ltS44_boxOk 6 ⟨947, 951, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_58 :
    ltS44_boxOk 6 ⟨951, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_59 :
    ltS44_boxOk 6 ⟨955, 959, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_60 :
    ltS44_boxOk 6 ⟨959, 963, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_61 :
    ltS44_boxOk 6 ⟨963, 967, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_62 :
    ltS44_boxOk 6 ⟨967, 971, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_63 :
    ltS44_boxOk 6 ⟨971, 975, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_64 :
    ltS44_boxOk 6 ⟨975, 979, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_65 :
    ltS44_boxOk 6 ⟨979, 983, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_66 :
    ltS44_boxOk 6 ⟨983, 987, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_67 :
    ltS44_boxOk 6 ⟨987, 991, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_68 :
    ltS44_boxOk 6 ⟨991, 995, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_69 :
    ltS44_boxOk 6 ⟨995, 999, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_70 :
    ltS44_boxOk 6 ⟨999, 1003, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_71 :
    ltS44_boxOk 6 ⟨1003, 1007, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_72 :
    ltS44_boxOk 6 ⟨1007, 1011, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_73 :
    ltS44_boxOk 6 ⟨1011, 1015, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_74 :
    ltS44_boxOk 6 ⟨1015, 1019, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_75 :
    ltS44_boxOk 6 ⟨1019, 1023, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_76 :
    ltS44_boxOk 6 ⟨1023, 1027, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_77 :
    ltS44_boxOk 6 ⟨1027, 1031, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_78 :
    ltS44_boxOk 6 ⟨1031, 1035, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_79 :
    ltS44_boxOk 6 ⟨1035, 1039, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_80 :
    ltS44_boxOk 6 ⟨1039, 1043, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_81 :
    ltS44_boxOk 6 ⟨1043, 1047, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_82 :
    ltS44_boxOk 6 ⟨1047, 1051, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_83 :
    ltS44_boxOk 6 ⟨1051, 1055, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_84 :
    ltS44_boxOk 6 ⟨1055, 1059, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_85 :
    ltS44_boxOk 6 ⟨1059, 1063, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_86 :
    ltS44_boxOk 6 ⟨1063, 1067, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_87 :
    ltS44_boxOk 6 ⟨1067, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_88 :
    ltS44_boxOk 6 ⟨1071, 1075, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_89 :
    ltS44_boxOk 6 ⟨1075, 1079, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_90 :
    ltS44_boxOk 6 ⟨1079, 1083, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_91 :
    ltS44_boxOk 6 ⟨1083, 1087, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_92 :
    ltS44_boxOk 6 ⟨1087, 1091, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_93 :
    ltS44_boxOk 6 ⟨1091, 1095, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_94 :
    ltS44_boxOk 6 ⟨1095, 1099, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_95 :
    ltS44_boxOk 6 ⟨1099, 1103, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_96 :
    ltS44_boxOk 6 ⟨1103, 1107, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_97 :
    ltS44_boxOk 6 ⟨1107, 1111, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_98 :
    ltS44_boxOk 6 ⟨1111, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_99 :
    ltS44_boxOk 6 ⟨1115, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_100 :
    ltS44_boxOk 6 ⟨1119, 1123, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_101 :
    ltS44_boxOk 6 ⟨1123, 1127, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_102 :
    ltS44_boxOk 6 ⟨1127, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_103 :
    ltS44_boxOk 6 ⟨1131, 1135, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_104 :
    ltS44_boxOk 6 ⟨1135, 1139, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_105 :
    ltS44_boxOk 6 ⟨1139, 1143, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_106 :
    ltS44_boxOk 6 ⟨1143, 1147, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_107 :
    ltS44_boxOk 6 ⟨1147, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_108 :
    ltS44_boxOk 6 ⟨1151, 1155, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_109 :
    ltS44_boxOk 6 ⟨1155, 1159, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_110 :
    ltS44_boxOk 6 ⟨1159, 1163, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_111 :
    ltS44_boxOk 6 ⟨1163, 1167, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_112 :
    ltS44_boxOk 6 ⟨1167, 1171, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_113 :
    ltS44_boxOk 6 ⟨1171, 1175, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_114 :
    ltS44_boxOk 6 ⟨1175, 1179, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_115 :
    ltS44_boxOk 6 ⟨1179, 1183, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_116 :
    ltS44_boxOk 6 ⟨1183, 1187, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_117 :
    ltS44_boxOk 6 ⟨1187, 1191, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_118 :
    ltS44_boxOk 6 ⟨1191, 1195, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_119 :
    ltS44_boxOk 6 ⟨1195, 1199, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_120 :
    ltS44_boxOk 6 ⟨1199, 1203, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_121 :
    ltS44_boxOk 6 ⟨1203, 1205, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_122 :
    ltS44_boxOk 6 ⟨1205, 1207, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_123 :
    ltS44_boxOk 6 ⟨1207, 1209, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_124 :
    ltS44_boxOk 6 ⟨1209, 1211, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_125 :
    ltS44_boxOk 6 ⟨1211, 1213, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_126 :
    ltS44_boxOk 6 ⟨1213, 1215, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_127 :
    ltS44_boxOk 6 ⟨1215, 1217, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_128 :
    ltS44_boxOk 6 ⟨1217, 1219, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_129 :
    ltS44_boxOk 6 ⟨1219, 1221, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_130 :
    ltS44_boxOk 6 ⟨1221, 1223, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_131 :
    ltS44_boxOk 6 ⟨1223, 1225, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_132 :
    ltS44_boxOk 6 ⟨1225, 1227, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_133 :
    ltS44_boxOk 6 ⟨1227, 1229, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_134 :
    ltS44_boxOk 6 ⟨1229, 1231, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_135 :
    ltS44_boxOk 6 ⟨1231, 1233, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_136 :
    ltS44_boxOk 6 ⟨1233, 1235, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_137 :
    ltS44_boxOk 6 ⟨1235, 1237, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_138 :
    ltS44_boxOk 6 ⟨1237, 1239, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_139 :
    ltS44_boxOk 6 ⟨1239, 1241, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_140 :
    ltS44_boxOk 6 ⟨1241, 1242, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_141 :
    ltS44_boxOk 6 ⟨1242, 1243, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_142 :
    ltS44_boxOk 6 ⟨1243, 1244, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_143 :
    ltS44_boxOk 6 ⟨1244, 1245, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_144 :
    ltS44_boxOk 6 ⟨1245, 1246, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_145 :
    ltS44_boxOk 6 ⟨1246, 1247, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_146 :
    ltS44_boxOk 6 ⟨1247, 1248, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_147 :
    ltS44_boxOk 6 ⟨1248, 1249, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_148 :
    ltS44_boxOk 6 ⟨1249, 1250, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_149 :
    ltS44_boxOk 6 ⟨1250, 1251, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_150 :
    ltS44_boxOk 6 ⟨1251, 1252, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_151 :
    ltS44_boxOk 6 ⟨1252, 1253, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_152 :
    ltS44_boxOk 6 ⟨1253, 1254, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_153 :
    ltS44_boxOk 6 ⟨1254, 1255, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_154 :
    ltS44_boxOk 6 ⟨1255, 1256, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_155 :
    ltS44_boxOk 6 ⟨1256, 1257, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_156 :
    ltS44_boxOk 6 ⟨1257, 1259, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_157 :
    ltS44_boxOk 6 ⟨1259, 1261, 128, 26, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_158 :
    ltS44_boxOk 6 ⟨1261, 1263, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_159 :
    ltS44_boxOk 6 ⟨1263, 1265, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_160 :
    ltS44_boxOk 6 ⟨1265, 1267, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_161 :
    ltS44_boxOk 6 ⟨1267, 1269, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_162 :
    ltS44_boxOk 6 ⟨1269, 1271, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_163 :
    ltS44_boxOk 6 ⟨1271, 1273, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_164 :
    ltS44_boxOk 6 ⟨1273, 1275, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_165 :
    ltS44_boxOk 6 ⟨1275, 1277, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_166 :
    ltS44_boxOk 6 ⟨1277, 1279, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_167 :
    ltS44_boxOk 6 ⟨1279, 1281, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_168 :
    ltS44_boxOk 6 ⟨1281, 1283, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_169 :
    ltS44_boxOk 6 ⟨1283, 1285, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_170 :
    ltS44_boxOk 6 ⟨1285, 1287, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_171 :
    ltS44_boxOk 6 ⟨1287, 1291, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_172 :
    ltS44_boxOk 6 ⟨1291, 1295, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_173 :
    ltS44_boxOk 6 ⟨1295, 1299, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_174 :
    ltS44_boxOk 6 ⟨1299, 1303, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_175 :
    ltS44_boxOk 6 ⟨1303, 1307, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_176 :
    ltS44_boxOk 6 ⟨1307, 1311, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_177 :
    ltS44_boxOk 6 ⟨1311, 1315, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_178 :
    ltS44_boxOk 6 ⟨1315, 1319, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_179 :
    ltS44_boxOk 6 ⟨1319, 1323, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_180 :
    ltS44_boxOk 6 ⟨1323, 1327, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_181 :
    ltS44_boxOk 6 ⟨1327, 1331, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_182 :
    ltS44_boxOk 6 ⟨1331, 1335, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_183 :
    ltS44_boxOk 6 ⟨1335, 1339, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_184 :
    ltS44_boxOk 6 ⟨1339, 1343, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_185 :
    ltS44_boxOk 6 ⟨1343, 1347, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_186 :
    ltS44_boxOk 6 ⟨1347, 1355, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_187 :
    ltS44_boxOk 6 ⟨1355, 1363, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_188 :
    ltS44_boxOk 6 ⟨1363, 1371, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_189 :
    ltS44_boxOk 6 ⟨1371, 1379, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_190 :
    ltS44_boxOk 6 ⟨1379, 1387, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_191 :
    ltS44_boxOk 6 ⟨1387, 1395, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_192 :
    ltS44_boxOk 6 ⟨1395, 1403, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_193 :
    ltS44_boxOk 6 ⟨1403, 1411, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_194 :
    ltS44_boxOk 6 ⟨1411, 1419, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_195 :
    ltS44_boxOk 6 ⟨1419, 1427, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_196 :
    ltS44_boxOk 6 ⟨1427, 1435, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_197 :
    ltS44_boxOk 6 ⟨1435, 1443, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_198 :
    ltS44_boxOk 6 ⟨1443, 1451, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_199 :
    ltS44_boxOk 6 ⟨1451, 1459, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_200 :
    ltS44_boxOk 6 ⟨1459, 1467, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_201 :
    ltS44_boxOk 6 ⟨1467, 1475, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_202 :
    ltS44_boxOk 6 ⟨1475, 1491, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_203 :
    ltS44_boxOk 6 ⟨1491, 1507, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_204 :
    ltS44_boxOk 6 ⟨1507, 1523, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_205 :
    ltS44_boxOk 6 ⟨1523, 1539, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_206 :
    ltS44_boxOk 6 ⟨1539, 1555, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_207 :
    ltS44_boxOk 6 ⟨1555, 1571, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_208 :
    ltS44_boxOk 6 ⟨1571, 1587, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_209 :
    ltS44_boxOk 6 ⟨1587, 1603, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_210 :
    ltS44_boxOk 6 ⟨1603, 1619, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_211 :
    ltS44_boxOk 6 ⟨1619, 1635, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_212 :
    ltS44_boxOk 6 ⟨1635, 1651, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_213 :
    ltS44_boxOk 6 ⟨1651, 1667, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_214 :
    ltS44_boxOk 6 ⟨1667, 1683, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_215 :
    ltS44_boxOk 6 ⟨1683, 1699, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_216 :
    ltS44_boxOk 6 ⟨1699, 1715, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_217 :
    ltS44_boxOk 6 ⟨1715, 1747, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_218 :
    ltS44_boxOk 6 ⟨1747, 1779, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_219 :
    ltS44_boxOk 6 ⟨1779, 1811, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_220 :
    ltS44_boxOk 6 ⟨1811, 1843, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_221 :
    ltS44_boxOk 6 ⟨1843, 1875, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_222 :
    ltS44_boxOk 6 ⟨1875, 1907, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_223 :
    ltS44_boxOk 6 ⟨1907, 1939, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_224 :
    ltS44_boxOk 6 ⟨1939, 1971, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_225 :
    ltS44_boxOk 6 ⟨1971, 2003, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_226 :
    ltS44_boxOk 6 ⟨2003, 2035, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_227 :
    ltS44_boxOk 6 ⟨2035, 2067, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_228 :
    ltS44_boxOk 6 ⟨2067, 2099, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_229 :
    ltS44_boxOk 6 ⟨2099, 2131, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_230 :
    ltS44_boxOk 6 ⟨2131, 2163, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_231 :
    ltS44_boxOk 6 ⟨2163, 2227, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_232 :
    ltS44_boxOk 6 ⟨2227, 2291, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_233 :
    ltS44_boxOk 6 ⟨2291, 2355, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_234 :
    ltS44_boxOk 6 ⟨2355, 2419, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_235 :
    ltS44_boxOk 6 ⟨2419, 2483, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_236 :
    ltS44_boxOk 6 ⟨2483, 2547, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_237 :
    ltS44_boxOk 6 ⟨2547, 2611, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_238 :
    ltS44_boxOk 6 ⟨2611, 2675, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_239 :
    ltS44_boxOk 6 ⟨2675, 2739, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_240 :
    ltS44_boxOk 6 ⟨2739, 2803, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_241 :
    ltS44_boxOk 6 ⟨2803, 2867, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_242 :
    ltS44_boxOk 6 ⟨2867, 2931, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_243 :
    ltS44_boxOk 6 ⟨2931, 3059, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_244 :
    ltS44_boxOk 6 ⟨3059, 3187, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_245 :
    ltS44_boxOk 6 ⟨3187, 3315, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_246 :
    ltS44_boxOk 6 ⟨3315, 3443, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_247 :
    ltS44_boxOk 6 ⟨3443, 3571, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_248 :
    ltS44_boxOk 6 ⟨3571, 3699, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_249 :
    ltS44_boxOk 6 ⟨3699, 3827, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_250 :
    ltS44_boxOk 6 ⟨3827, 3955, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_251 :
    ltS44_boxOk 6 ⟨3955, 4083, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_252 :
    ltS44_boxOk 6 ⟨4083, 4211, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_253 :
    ltS44_boxOk 6 ⟨4211, 4339, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_254 :
    ltS44_boxOk 6 ⟨4339, 4467, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_255 :
    ltS44_boxOk 6 ⟨4467, 4723, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_256 :
    ltS44_boxOk 6 ⟨4723, 4979, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_257 :
    ltS44_boxOk 6 ⟨4979, 5235, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_258 :
    ltS44_boxOk 6 ⟨5235, 5491, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_259 :
    ltS44_boxOk 6 ⟨5491, 5747, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_260 :
    ltS44_boxOk 6 ⟨5747, 6003, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_261 :
    ltS44_boxOk 6 ⟨6003, 6259, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_262 :
    ltS44_boxOk 6 ⟨6259, 6515, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_263 :
    ltS44_boxOk 6 ⟨6515, 6771, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_264 :
    ltS44_boxOk 6 ⟨6771, 7027, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_265 :
    ltS44_boxOk 6 ⟨7027, 7283, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_266 :
    ltS44_boxOk 6 ⟨7283, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS44_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      959 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      7 1 (ltS44_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_59 <|
  hr
private theorem ltS44_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      1199 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      959 128 (ltS44_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_119 <|
  hr
private theorem ltS44_sp6_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      1323 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      1199 128 (ltS44_sp6_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_179 <|
  hr
private theorem ltS44_sp6_ok_s3 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      2739 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      1323 128 (ltS44_sp6_boxes_c3 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_219 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_220 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_221 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_222 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_223 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_224 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_225 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_226 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_227 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_228 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_229 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_230 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_231 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_232 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_233 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_234 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_235 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_236 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_237 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_238 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_239 <|
  hr
private theorem ltS44_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      2739 128 ltS44_sp6_boxes_c4 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_240 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_241 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_242 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_243 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_244 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_245 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_246 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_247 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_248 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_249 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_250 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_251 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_252 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_253 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_254 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_255 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_256 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_257 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_258 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_259 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_260 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_261 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_262 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_263 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_264 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_265 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS44_sp6_266 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS44_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS44_m11 ltS44_m11Col ltS44_hsI
      6 60 1
      7 1 ltS44_sp6_boxes = true :=
  ltS44_sp6_ok_s0 <|
  ltS44_sp6_ok_s1 <|
  ltS44_sp6_ok_s2 <|
  ltS44_sp6_ok_s3 <|
  ltS44_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
