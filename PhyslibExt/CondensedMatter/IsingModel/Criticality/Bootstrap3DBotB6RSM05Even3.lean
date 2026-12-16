/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM05Core

/-!
# Mixed Even Chunk 3 for `[0.517625,0.51775]x[1.3997,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6rsm_05` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_05_ev6_0 :
    b6rsm_05_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_1 :
    b6rsm_05_evBoxOk 6 ⟨1793, 1794, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_2 :
    b6rsm_05_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_3 :
    b6rsm_05_evBoxOk 6 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_4 :
    b6rsm_05_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_5 :
    b6rsm_05_evBoxOk 6 ⟨900, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_6 :
    b6rsm_05_evBoxOk 6 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_7 :
    b6rsm_05_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_8 :
    b6rsm_05_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_9 :
    b6rsm_05_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_10 :
    b6rsm_05_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_11 :
    b6rsm_05_evBoxOk 6 ⟨911, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_12 :
    b6rsm_05_evBoxOk 6 ⟨913, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_13 :
    b6rsm_05_evBoxOk 6 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_14 :
    b6rsm_05_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_15 :
    b6rsm_05_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_16 :
    b6rsm_05_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_17 :
    b6rsm_05_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_18 :
    b6rsm_05_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_19 :
    b6rsm_05_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_20 :
    b6rsm_05_evBoxOk 6 ⟨943, 947, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_21 :
    b6rsm_05_evBoxOk 6 ⟨947, 951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_22 :
    b6rsm_05_evBoxOk 6 ⟨951, 955, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_23 :
    b6rsm_05_evBoxOk 6 ⟨955, 959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_24 :
    b6rsm_05_evBoxOk 6 ⟨959, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_25 :
    b6rsm_05_evBoxOk 6 ⟨963, 967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_26 :
    b6rsm_05_evBoxOk 6 ⟨967, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_27 :
    b6rsm_05_evBoxOk 6 ⟨971, 975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_28 :
    b6rsm_05_evBoxOk 6 ⟨975, 979, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_29 :
    b6rsm_05_evBoxOk 6 ⟨979, 983, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_30 :
    b6rsm_05_evBoxOk 6 ⟨983, 987, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_31 :
    b6rsm_05_evBoxOk 6 ⟨987, 991, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_32 :
    b6rsm_05_evBoxOk 6 ⟨991, 995, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_33 :
    b6rsm_05_evBoxOk 6 ⟨995, 999, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_34 :
    b6rsm_05_evBoxOk 6 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_35 :
    b6rsm_05_evBoxOk 6 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_36 :
    b6rsm_05_evBoxOk 6 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_37 :
    b6rsm_05_evBoxOk 6 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_38 :
    b6rsm_05_evBoxOk 6 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_39 :
    b6rsm_05_evBoxOk 6 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_40 :
    b6rsm_05_evBoxOk 6 ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_41 :
    b6rsm_05_evBoxOk 6 ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_42 :
    b6rsm_05_evBoxOk 6 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_43 :
    b6rsm_05_evBoxOk 6 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_44 :
    b6rsm_05_evBoxOk 6 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_45 :
    b6rsm_05_evBoxOk 6 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_46 :
    b6rsm_05_evBoxOk 6 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_47 :
    b6rsm_05_evBoxOk 6 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_48 :
    b6rsm_05_evBoxOk 6 ⟨1055, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_49 :
    b6rsm_05_evBoxOk 6 ⟨1059, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_50 :
    b6rsm_05_evBoxOk 6 ⟨1063, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_51 :
    b6rsm_05_evBoxOk 6 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_52 :
    b6rsm_05_evBoxOk 6 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_53 :
    b6rsm_05_evBoxOk 6 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_54 :
    b6rsm_05_evBoxOk 6 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_55 :
    b6rsm_05_evBoxOk 6 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_56 :
    b6rsm_05_evBoxOk 6 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_57 :
    b6rsm_05_evBoxOk 6 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_58 :
    b6rsm_05_evBoxOk 6 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_59 :
    b6rsm_05_evBoxOk 6 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_60 :
    b6rsm_05_evBoxOk 6 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_61 :
    b6rsm_05_evBoxOk 6 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_62 :
    b6rsm_05_evBoxOk 6 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_63 :
    b6rsm_05_evBoxOk 6 ⟨1091, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_64 :
    b6rsm_05_evBoxOk 6 ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_65 :
    b6rsm_05_evBoxOk 6 ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_66 :
    b6rsm_05_evBoxOk 6 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_67 :
    b6rsm_05_evBoxOk 6 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_68 :
    b6rsm_05_evBoxOk 6 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_69 :
    b6rsm_05_evBoxOk 6 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_70 :
    b6rsm_05_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_71 :
    b6rsm_05_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_72 :
    b6rsm_05_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_73 :
    b6rsm_05_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_74 :
    b6rsm_05_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_75 :
    b6rsm_05_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_76 :
    b6rsm_05_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_77 :
    b6rsm_05_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_78 :
    b6rsm_05_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_79 :
    b6rsm_05_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_80 :
    b6rsm_05_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_81 :
    b6rsm_05_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_82 :
    b6rsm_05_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_83 :
    b6rsm_05_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_84 :
    b6rsm_05_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_85 :
    b6rsm_05_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_86 :
    b6rsm_05_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_87 :
    b6rsm_05_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_88 :
    b6rsm_05_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_89 :
    b6rsm_05_evBoxOk 6 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_90 :
    b6rsm_05_evBoxOk 6 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_91 :
    b6rsm_05_evBoxOk 6 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_92 :
    b6rsm_05_evBoxOk 6 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_93 :
    b6rsm_05_evBoxOk 6 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_94 :
    b6rsm_05_evBoxOk 6 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_95 :
    b6rsm_05_evBoxOk 6 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_96 :
    b6rsm_05_evBoxOk 6 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_97 :
    b6rsm_05_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_98 :
    b6rsm_05_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_99 :
    b6rsm_05_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_100 :
    b6rsm_05_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_101 :
    b6rsm_05_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_102 :
    b6rsm_05_evBoxOk 6 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_103 :
    b6rsm_05_evBoxOk 6 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_104 :
    b6rsm_05_evBoxOk 6 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_105 :
    b6rsm_05_evBoxOk 6 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_106 :
    b6rsm_05_evBoxOk 6 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_107 :
    b6rsm_05_evBoxOk 6 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_108 :
    b6rsm_05_evBoxOk 6 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_109 :
    b6rsm_05_evBoxOk 6 ⟨1275, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_110 :
    b6rsm_05_evBoxOk 6 ⟨1279, 1283, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_111 :
    b6rsm_05_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_112 :
    b6rsm_05_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_113 :
    b6rsm_05_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_114 :
    b6rsm_05_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_115 :
    b6rsm_05_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_116 :
    b6rsm_05_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_117 :
    b6rsm_05_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_118 :
    b6rsm_05_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_119 :
    b6rsm_05_evBoxOk 6 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_120 :
    b6rsm_05_evBoxOk 6 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_121 :
    b6rsm_05_evBoxOk 6 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_122 :
    b6rsm_05_evBoxOk 6 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_123 :
    b6rsm_05_evBoxOk 6 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_124 :
    b6rsm_05_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_125 :
    b6rsm_05_evBoxOk 6 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_126 :
    b6rsm_05_evBoxOk 6 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_127 :
    b6rsm_05_evBoxOk 6 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_128 :
    b6rsm_05_evBoxOk 6 ⟨1317, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_129 :
    b6rsm_05_evBoxOk 6 ⟨1319, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_130 :
    b6rsm_05_evBoxOk 6 ⟨1321, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_131 :
    b6rsm_05_evBoxOk 6 ⟨1323, 1325, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_132 :
    b6rsm_05_evBoxOk 6 ⟨1325, 1327, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_133 :
    b6rsm_05_evBoxOk 6 ⟨1327, 1328, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_134 :
    b6rsm_05_evBoxOk 6 ⟨1328, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_135 :
    b6rsm_05_evBoxOk 6 ⟨1329, 1330, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_136 :
    b6rsm_05_evBoxOk 6 ⟨1330, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_137 :
    b6rsm_05_evBoxOk 6 ⟨1331, 1332, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_138 :
    b6rsm_05_evBoxOk 6 ⟨1332, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_139 :
    b6rsm_05_evBoxOk 6 ⟨1333, 1334, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_140 :
    b6rsm_05_evBoxOk 6 ⟨1334, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_141 :
    b6rsm_05_evBoxOk 6 ⟨1335, 1336, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_142 :
    b6rsm_05_evBoxOk 6 ⟨668, 669, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_143 :
    b6rsm_05_evBoxOk 6 ⟨669, 670, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_144 :
    b6rsm_05_evBoxOk 6 ⟨670, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_145 :
    b6rsm_05_evBoxOk 6 ⟨671, 672, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_146 :
    b6rsm_05_evBoxOk 6 ⟨672, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_147 :
    b6rsm_05_evBoxOk 6 ⟨673, 674, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_148 :
    b6rsm_05_evBoxOk 6 ⟨674, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_149 :
    b6rsm_05_evBoxOk 6 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_150 :
    b6rsm_05_evBoxOk 6 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_151 :
    b6rsm_05_evBoxOk 6 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_152 :
    b6rsm_05_evBoxOk 6 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_153 :
    b6rsm_05_evBoxOk 6 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_154 :
    b6rsm_05_evBoxOk 6 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_155 :
    b6rsm_05_evBoxOk 6 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_156 :
    b6rsm_05_evBoxOk 6 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_157 :
    b6rsm_05_evBoxOk 6 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_158 :
    b6rsm_05_evBoxOk 6 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_159 :
    b6rsm_05_evBoxOk 6 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_160 :
    b6rsm_05_evBoxOk 6 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_161 :
    b6rsm_05_evBoxOk 6 ⟨687, 688, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_162 :
    b6rsm_05_evBoxOk 6 ⟨344, 345, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_163 :
    b6rsm_05_evBoxOk 6 ⟨345, 346, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_164 :
    b6rsm_05_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_165 :
    b6rsm_05_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_166 :
    b6rsm_05_evBoxOk 6 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_167 :
    b6rsm_05_evBoxOk 6 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_168 :
    b6rsm_05_evBoxOk 6 ⟨350, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_169 :
    b6rsm_05_evBoxOk 6 ⟨351, 352, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_170 :
    b6rsm_05_evBoxOk 6 ⟨352, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_171 :
    b6rsm_05_evBoxOk 6 ⟨353, 354, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_172 :
    b6rsm_05_evBoxOk 6 ⟨354, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_173 :
    b6rsm_05_evBoxOk 6 ⟨355, 356, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_174 :
    b6rsm_05_evBoxOk 6 ⟨356, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_175 :
    b6rsm_05_evBoxOk 6 ⟨357, 358, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_176 :
    b6rsm_05_evBoxOk 6 ⟨358, 359, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_177 :
    b6rsm_05_evBoxOk 6 ⟨359, 360, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_178 :
    b6rsm_05_evBoxOk 6 ⟨360, 361, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_179 :
    b6rsm_05_evBoxOk 6 ⟨361, 362, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_180 :
    b6rsm_05_evBoxOk 6 ⟨362, 363, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_181 :
    b6rsm_05_evBoxOk 6 ⟨363, 364, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_182 :
    b6rsm_05_evBoxOk 6 ⟨364, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_183 :
    b6rsm_05_evBoxOk 6 ⟨365, 366, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_184 :
    b6rsm_05_evBoxOk 6 ⟨183, 184, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_185 :
    b6rsm_05_evBoxOk 6 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_186 :
    b6rsm_05_evBoxOk 6 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_187 :
    b6rsm_05_evBoxOk 6 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_188 :
    b6rsm_05_evBoxOk 6 ⟨187, 188, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_189 :
    b6rsm_05_evBoxOk 6 ⟨188, 189, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_190 :
    b6rsm_05_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_191 :
    b6rsm_05_evBoxOk 6 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_192 :
    b6rsm_05_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_193 :
    b6rsm_05_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_194 :
    b6rsm_05_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_195 :
    b6rsm_05_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_196 :
    b6rsm_05_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_197 :
    b6rsm_05_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_198 :
    b6rsm_05_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_199 :
    b6rsm_05_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_200 :
    b6rsm_05_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_201 :
    b6rsm_05_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_202 :
    b6rsm_05_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_203 :
    b6rsm_05_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_204 :
    b6rsm_05_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_205 :
    b6rsm_05_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_206 :
    b6rsm_05_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_207 :
    b6rsm_05_evBoxOk 6 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_208 :
    b6rsm_05_evBoxOk 6 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_209 :
    b6rsm_05_evBoxOk 6 ⟨104, 105, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_210 :
    b6rsm_05_evBoxOk 6 ⟨105, 106, 8, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_211 :
    b6rsm_05_evBoxOk 6 ⟨106, 107, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_212 :
    b6rsm_05_evBoxOk 6 ⟨107, 108, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_213 :
    b6rsm_05_evBoxOk 6 ⟨108, 109, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_214 :
    b6rsm_05_evBoxOk 6 ⟨109, 110, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_215 :
    b6rsm_05_evBoxOk 6 ⟨110, 111, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_216 :
    b6rsm_05_evBoxOk 6 ⟨111, 112, 8, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_217 :
    b6rsm_05_evBoxOk 6 ⟨112, 113, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_218 :
    b6rsm_05_evBoxOk 6 ⟨113, 114, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_219 :
    b6rsm_05_evBoxOk 6 ⟨114, 115, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_220 :
    b6rsm_05_evBoxOk 6 ⟨115, 116, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_221 :
    b6rsm_05_evBoxOk 6 ⟨116, 117, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_222 :
    b6rsm_05_evBoxOk 6 ⟨117, 118, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_223 :
    b6rsm_05_evBoxOk 6 ⟨118, 119, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_224 :
    b6rsm_05_evBoxOk 6 ⟨119, 120, 8, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_225 :
    b6rsm_05_evBoxOk 6 ⟨120, 121, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_226 :
    b6rsm_05_evBoxOk 6 ⟨121, 122, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_227 :
    b6rsm_05_evBoxOk 6 ⟨122, 123, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_228 :
    b6rsm_05_evBoxOk 6 ⟨123, 124, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_229 :
    b6rsm_05_evBoxOk 6 ⟨124, 125, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_230 :
    b6rsm_05_evBoxOk 6 ⟨125, 126, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_231 :
    b6rsm_05_evBoxOk 6 ⟨126, 127, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_232 :
    b6rsm_05_evBoxOk 6 ⟨127, 128, 8, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_233 :
    b6rsm_05_evBoxOk 6 ⟨64, 65, 4, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_234 :
    b6rsm_05_evBoxOk 6 ⟨65, 66, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_235 :
    b6rsm_05_evBoxOk 6 ⟨66, 67, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_236 :
    b6rsm_05_evBoxOk 6 ⟨67, 68, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_237 :
    b6rsm_05_evBoxOk 6 ⟨68, 69, 4, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_238 :
    b6rsm_05_evBoxOk 6 ⟨69, 70, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_239 :
    b6rsm_05_evBoxOk 6 ⟨70, 71, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_240 :
    b6rsm_05_evBoxOk 6 ⟨71, 72, 4, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_241 :
    b6rsm_05_evBoxOk 6 ⟨72, 73, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_242 :
    b6rsm_05_evBoxOk 6 ⟨73, 74, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_243 :
    b6rsm_05_evBoxOk 6 ⟨74, 75, 4, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_244 :
    b6rsm_05_evBoxOk 6 ⟨75, 76, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_245 :
    b6rsm_05_evBoxOk 6 ⟨76, 77, 4, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_246 :
    b6rsm_05_evBoxOk 6 ⟨77, 78, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_247 :
    b6rsm_05_evBoxOk 6 ⟨78, 79, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_248 :
    b6rsm_05_evBoxOk 6 ⟨79, 80, 4, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_249 :
    b6rsm_05_evBoxOk 6 ⟨80, 81, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_250 :
    b6rsm_05_evBoxOk 6 ⟨81, 82, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_251 :
    b6rsm_05_evBoxOk 6 ⟨82, 83, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_252 :
    b6rsm_05_evBoxOk 6 ⟨83, 84, 4, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_253 :
    b6rsm_05_evBoxOk 6 ⟨42, 43, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_254 :
    b6rsm_05_evBoxOk 6 ⟨43, 44, 2, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_255 :
    b6rsm_05_evBoxOk 6 ⟨44, 45, 2, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_256 :
    b6rsm_05_evBoxOk 6 ⟨45, 46, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_257 :
    b6rsm_05_evBoxOk 6 ⟨46, 47, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_258 :
    b6rsm_05_evBoxOk 6 ⟨47, 48, 2, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_259 :
    b6rsm_05_evBoxOk 6 ⟨48, 49, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_260 :
    b6rsm_05_evBoxOk 6 ⟨49, 50, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_261 :
    b6rsm_05_evBoxOk 6 ⟨50, 51, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_262 :
    b6rsm_05_evBoxOk 6 ⟨51, 52, 2, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_263 :
    b6rsm_05_evBoxOk 6 ⟨52, 53, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_264 :
    b6rsm_05_evBoxOk 6 ⟨53, 54, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_265 :
    b6rsm_05_evBoxOk 6 ⟨54, 55, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_266 :
    b6rsm_05_evBoxOk 6 ⟨55, 56, 2, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_267 :
    b6rsm_05_evBoxOk 6 ⟨56, 57, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_268 :
    b6rsm_05_evBoxOk 6 ⟨57, 58, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_269 :
    b6rsm_05_evBoxOk 6 ⟨58, 59, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_270 :
    b6rsm_05_evBoxOk 6 ⟨59, 60, 2, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_271 :
    b6rsm_05_evBoxOk 6 ⟨60, 61, 2, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_272 :
    b6rsm_05_evBoxOk 6 ⟨61, 63, 2, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_273 :
    b6rsm_05_evBoxOk 6 ⟨63, 65, 2, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_274 :
    b6rsm_05_evBoxOk 6 ⟨65, 67, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_275 :
    b6rsm_05_evBoxOk 6 ⟨67, 69, 2, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_276 :
    b6rsm_05_evBoxOk 6 ⟨69, 71, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_277 :
    b6rsm_05_evBoxOk 6 ⟨71, 73, 2, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_278 :
    b6rsm_05_evBoxOk 6 ⟨73, 75, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_279 :
    b6rsm_05_evBoxOk 6 ⟨75, 77, 2, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_280 :
    b6rsm_05_evBoxOk 6 ⟨77, 79, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_281 :
    b6rsm_05_evBoxOk 6 ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_282 :
    b6rsm_05_evBoxOk 6 ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_283 :
    b6rsm_05_evBoxOk 6 ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_284 :
    b6rsm_05_evBoxOk 6 ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_285 :
    b6rsm_05_evBoxOk 6 ⟨87, 89, 2, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_286 :
    b6rsm_05_evBoxOk 6 ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_287 :
    b6rsm_05_evBoxOk 6 ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_288 :
    b6rsm_05_evBoxOk 6 ⟨93, 96, 2, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_05_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      1085 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      7 1 (b6rsm_05_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_59 <|
  hr
private theorem b6rsm_05_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      1301 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      1085 128 (b6rsm_05_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_119 <|
  hr
private theorem b6rsm_05_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      362 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      1301 128 (b6rsm_05_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_179 <|
  hr
private theorem b6rsm_05_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      71 4 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      362 32 (b6rsm_05_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_239 <|
  hr
private theorem b6rsm_05_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      71 4 b6rsm_05_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_05_ev6_288 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_05_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_05_m11 b6rsm_05_m12 b6rsm_05_m22
      b6rsm_05_m11Col b6rsm_05_m12Col b6rsm_05_m22Col
      b6rsm_05_hsI b6rsm_05_hσI b6rsm_05_heI
      6 48 1
      7 1 b6rsm_05_ev6_boxes = true :=
  b6rsm_05_ev6_ok_s0 <|
  b6rsm_05_ev6_ok_s1 <|
  b6rsm_05_ev6_ok_s2 <|
  b6rsm_05_ev6_ok_s3 <|
  b6rsm_05_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
