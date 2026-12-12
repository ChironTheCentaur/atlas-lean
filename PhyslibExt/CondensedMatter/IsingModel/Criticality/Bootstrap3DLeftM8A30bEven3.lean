/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A30bCore

/-!
# Mixed Even Chunk 3 for `[0.516,0.517]x[1.2725,1.275]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m8a_30b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_30b_ev6_0 :
    m8a_30b_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_1 :
    m8a_30b_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_2 :
    m8a_30b_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_3 :
    m8a_30b_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_4 :
    m8a_30b_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_5 :
    m8a_30b_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_6 :
    m8a_30b_evBoxOk 6 ⟨907, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_7 :
    m8a_30b_evBoxOk 6 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_8 :
    m8a_30b_evBoxOk 6 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_9 :
    m8a_30b_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_10 :
    m8a_30b_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_11 :
    m8a_30b_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_12 :
    m8a_30b_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_13 :
    m8a_30b_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_14 :
    m8a_30b_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_15 :
    m8a_30b_evBoxOk 6 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_16 :
    m8a_30b_evBoxOk 6 ⟨947, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_17 :
    m8a_30b_evBoxOk 6 ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_18 :
    m8a_30b_evBoxOk 6 ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_19 :
    m8a_30b_evBoxOk 6 ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_20 :
    m8a_30b_evBoxOk 6 ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_21 :
    m8a_30b_evBoxOk 6 ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_22 :
    m8a_30b_evBoxOk 6 ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_23 :
    m8a_30b_evBoxOk 6 ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_24 :
    m8a_30b_evBoxOk 6 ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_25 :
    m8a_30b_evBoxOk 6 ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_26 :
    m8a_30b_evBoxOk 6 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_27 :
    m8a_30b_evBoxOk 6 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_28 :
    m8a_30b_evBoxOk 6 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_29 :
    m8a_30b_evBoxOk 6 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_30 :
    m8a_30b_evBoxOk 6 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_31 :
    m8a_30b_evBoxOk 6 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_32 :
    m8a_30b_evBoxOk 6 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_33 :
    m8a_30b_evBoxOk 6 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_34 :
    m8a_30b_evBoxOk 6 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_35 :
    m8a_30b_evBoxOk 6 ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_36 :
    m8a_30b_evBoxOk 6 ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_37 :
    m8a_30b_evBoxOk 6 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_38 :
    m8a_30b_evBoxOk 6 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_39 :
    m8a_30b_evBoxOk 6 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_40 :
    m8a_30b_evBoxOk 6 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_41 :
    m8a_30b_evBoxOk 6 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_42 :
    m8a_30b_evBoxOk 6 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_43 :
    m8a_30b_evBoxOk 6 ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_44 :
    m8a_30b_evBoxOk 6 ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_45 :
    m8a_30b_evBoxOk 6 ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_46 :
    m8a_30b_evBoxOk 6 ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_47 :
    m8a_30b_evBoxOk 6 ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_48 :
    m8a_30b_evBoxOk 6 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_49 :
    m8a_30b_evBoxOk 6 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_50 :
    m8a_30b_evBoxOk 6 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_51 :
    m8a_30b_evBoxOk 6 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_52 :
    m8a_30b_evBoxOk 6 ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_53 :
    m8a_30b_evBoxOk 6 ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_54 :
    m8a_30b_evBoxOk 6 ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_55 :
    m8a_30b_evBoxOk 6 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_56 :
    m8a_30b_evBoxOk 6 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_57 :
    m8a_30b_evBoxOk 6 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_58 :
    m8a_30b_evBoxOk 6 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_59 :
    m8a_30b_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_60 :
    m8a_30b_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_61 :
    m8a_30b_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_62 :
    m8a_30b_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_63 :
    m8a_30b_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_64 :
    m8a_30b_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_65 :
    m8a_30b_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_66 :
    m8a_30b_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_67 :
    m8a_30b_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_68 :
    m8a_30b_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_69 :
    m8a_30b_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_70 :
    m8a_30b_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_71 :
    m8a_30b_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_72 :
    m8a_30b_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_73 :
    m8a_30b_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_74 :
    m8a_30b_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_75 :
    m8a_30b_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_76 :
    m8a_30b_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_77 :
    m8a_30b_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_78 :
    m8a_30b_evBoxOk 6 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_79 :
    m8a_30b_evBoxOk 6 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_80 :
    m8a_30b_evBoxOk 6 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_81 :
    m8a_30b_evBoxOk 6 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_82 :
    m8a_30b_evBoxOk 6 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_83 :
    m8a_30b_evBoxOk 6 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_84 :
    m8a_30b_evBoxOk 6 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_85 :
    m8a_30b_evBoxOk 6 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_86 :
    m8a_30b_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_87 :
    m8a_30b_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_88 :
    m8a_30b_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_89 :
    m8a_30b_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_90 :
    m8a_30b_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_91 :
    m8a_30b_evBoxOk 6 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_92 :
    m8a_30b_evBoxOk 6 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_93 :
    m8a_30b_evBoxOk 6 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_94 :
    m8a_30b_evBoxOk 6 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_95 :
    m8a_30b_evBoxOk 6 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_96 :
    m8a_30b_evBoxOk 6 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_97 :
    m8a_30b_evBoxOk 6 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_98 :
    m8a_30b_evBoxOk 6 ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_99 :
    m8a_30b_evBoxOk 6 ⟨1279, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_100 :
    m8a_30b_evBoxOk 6 ⟨1283, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_101 :
    m8a_30b_evBoxOk 6 ⟨1287, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_102 :
    m8a_30b_evBoxOk 6 ⟨1291, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_103 :
    m8a_30b_evBoxOk 6 ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_104 :
    m8a_30b_evBoxOk 6 ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_105 :
    m8a_30b_evBoxOk 6 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_106 :
    m8a_30b_evBoxOk 6 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_107 :
    m8a_30b_evBoxOk 6 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_108 :
    m8a_30b_evBoxOk 6 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_109 :
    m8a_30b_evBoxOk 6 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_110 :
    m8a_30b_evBoxOk 6 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_111 :
    m8a_30b_evBoxOk 6 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_112 :
    m8a_30b_evBoxOk 6 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_113 :
    m8a_30b_evBoxOk 6 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_114 :
    m8a_30b_evBoxOk 6 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_115 :
    m8a_30b_evBoxOk 6 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_116 :
    m8a_30b_evBoxOk 6 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_117 :
    m8a_30b_evBoxOk 6 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_118 :
    m8a_30b_evBoxOk 6 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_119 :
    m8a_30b_evBoxOk 6 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_120 :
    m8a_30b_evBoxOk 6 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_121 :
    m8a_30b_evBoxOk 6 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_122 :
    m8a_30b_evBoxOk 6 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_123 :
    m8a_30b_evBoxOk 6 ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_124 :
    m8a_30b_evBoxOk 6 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_125 :
    m8a_30b_evBoxOk 6 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_126 :
    m8a_30b_evBoxOk 6 ⟨1387, 1391, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_127 :
    m8a_30b_evBoxOk 6 ⟨1391, 1395, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_128 :
    m8a_30b_evBoxOk 6 ⟨1395, 1403, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_129 :
    m8a_30b_evBoxOk 6 ⟨1403, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_130 :
    m8a_30b_evBoxOk 6 ⟨1411, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_131 :
    m8a_30b_evBoxOk 6 ⟨1419, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_132 :
    m8a_30b_evBoxOk 6 ⟨1427, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_133 :
    m8a_30b_evBoxOk 6 ⟨1435, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_134 :
    m8a_30b_evBoxOk 6 ⟨1443, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_135 :
    m8a_30b_evBoxOk 6 ⟨1451, 1459, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_136 :
    m8a_30b_evBoxOk 6 ⟨1459, 1467, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_137 :
    m8a_30b_evBoxOk 6 ⟨1467, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_138 :
    m8a_30b_evBoxOk 6 ⟨1475, 1483, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_139 :
    m8a_30b_evBoxOk 6 ⟨1483, 1491, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_140 :
    m8a_30b_evBoxOk 6 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_141 :
    m8a_30b_evBoxOk 6 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_142 :
    m8a_30b_evBoxOk 6 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_143 :
    m8a_30b_evBoxOk 6 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_144 :
    m8a_30b_evBoxOk 6 ⟨1523, 1531, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_145 :
    m8a_30b_evBoxOk 6 ⟨1531, 1539, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_146 :
    m8a_30b_evBoxOk 6 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_147 :
    m8a_30b_evBoxOk 6 ⟨1547, 1563, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_148 :
    m8a_30b_evBoxOk 6 ⟨1563, 1579, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_149 :
    m8a_30b_evBoxOk 6 ⟨1579, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_150 :
    m8a_30b_evBoxOk 6 ⟨1595, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_151 :
    m8a_30b_evBoxOk 6 ⟨1611, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_152 :
    m8a_30b_evBoxOk 6 ⟨1627, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_153 :
    m8a_30b_evBoxOk 6 ⟨1643, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_154 :
    m8a_30b_evBoxOk 6 ⟨1659, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_155 :
    m8a_30b_evBoxOk 6 ⟨1675, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_156 :
    m8a_30b_evBoxOk 6 ⟨1691, 1707, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_157 :
    m8a_30b_evBoxOk 6 ⟨1707, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_158 :
    m8a_30b_evBoxOk 6 ⟨1723, 1739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_159 :
    m8a_30b_evBoxOk 6 ⟨1739, 1755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_160 :
    m8a_30b_evBoxOk 6 ⟨1755, 1771, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_161 :
    m8a_30b_evBoxOk 6 ⟨1771, 1787, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_162 :
    m8a_30b_evBoxOk 6 ⟨1787, 1803, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_163 :
    m8a_30b_evBoxOk 6 ⟨1803, 1819, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_164 :
    m8a_30b_evBoxOk 6 ⟨1819, 1835, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_165 :
    m8a_30b_evBoxOk 6 ⟨1835, 1867, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_166 :
    m8a_30b_evBoxOk 6 ⟨1867, 1899, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_167 :
    m8a_30b_evBoxOk 6 ⟨1899, 1931, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_168 :
    m8a_30b_evBoxOk 6 ⟨1931, 1963, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_169 :
    m8a_30b_evBoxOk 6 ⟨1963, 1995, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_170 :
    m8a_30b_evBoxOk 6 ⟨1995, 2027, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_171 :
    m8a_30b_evBoxOk 6 ⟨2027, 2059, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_172 :
    m8a_30b_evBoxOk 6 ⟨2059, 2091, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_173 :
    m8a_30b_evBoxOk 6 ⟨2091, 2123, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_174 :
    m8a_30b_evBoxOk 6 ⟨2123, 2155, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_175 :
    m8a_30b_evBoxOk 6 ⟨2155, 2187, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_176 :
    m8a_30b_evBoxOk 6 ⟨2187, 2219, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_177 :
    m8a_30b_evBoxOk 6 ⟨2219, 2251, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_178 :
    m8a_30b_evBoxOk 6 ⟨2251, 2283, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_179 :
    m8a_30b_evBoxOk 6 ⟨2283, 2315, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_180 :
    m8a_30b_evBoxOk 6 ⟨2315, 2347, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_181 :
    m8a_30b_evBoxOk 6 ⟨2347, 2379, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_182 :
    m8a_30b_evBoxOk 6 ⟨2379, 2443, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_183 :
    m8a_30b_evBoxOk 6 ⟨2443, 2507, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_184 :
    m8a_30b_evBoxOk 6 ⟨2507, 2571, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_185 :
    m8a_30b_evBoxOk 6 ⟨2571, 2635, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_186 :
    m8a_30b_evBoxOk 6 ⟨2635, 2699, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_187 :
    m8a_30b_evBoxOk 6 ⟨2699, 2763, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_188 :
    m8a_30b_evBoxOk 6 ⟨2763, 2827, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_189 :
    m8a_30b_evBoxOk 6 ⟨2827, 2891, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_190 :
    m8a_30b_evBoxOk 6 ⟨2891, 2955, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_191 :
    m8a_30b_evBoxOk 6 ⟨2955, 3019, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_192 :
    m8a_30b_evBoxOk 6 ⟨3019, 3083, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_193 :
    m8a_30b_evBoxOk 6 ⟨3083, 3147, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_194 :
    m8a_30b_evBoxOk 6 ⟨3147, 3211, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_195 :
    m8a_30b_evBoxOk 6 ⟨3211, 3275, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_196 :
    m8a_30b_evBoxOk 6 ⟨3275, 3339, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_197 :
    m8a_30b_evBoxOk 6 ⟨3339, 3403, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_198 :
    m8a_30b_evBoxOk 6 ⟨3403, 3467, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_199 :
    m8a_30b_evBoxOk 6 ⟨3467, 3531, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_200 :
    m8a_30b_evBoxOk 6 ⟨3531, 3659, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_201 :
    m8a_30b_evBoxOk 6 ⟨3659, 3787, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_202 :
    m8a_30b_evBoxOk 6 ⟨3787, 3915, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_203 :
    m8a_30b_evBoxOk 6 ⟨3915, 4043, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_204 :
    m8a_30b_evBoxOk 6 ⟨4043, 4171, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_205 :
    m8a_30b_evBoxOk 6 ⟨4171, 4299, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_206 :
    m8a_30b_evBoxOk 6 ⟨4299, 4427, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_207 :
    m8a_30b_evBoxOk 6 ⟨4427, 4555, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_208 :
    m8a_30b_evBoxOk 6 ⟨4555, 4683, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_209 :
    m8a_30b_evBoxOk 6 ⟨4683, 4811, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_210 :
    m8a_30b_evBoxOk 6 ⟨4811, 4939, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_211 :
    m8a_30b_evBoxOk 6 ⟨4939, 5067, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_212 :
    m8a_30b_evBoxOk 6 ⟨5067, 5195, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_213 :
    m8a_30b_evBoxOk 6 ⟨5195, 5323, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_214 :
    m8a_30b_evBoxOk 6 ⟨5323, 5451, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_215 :
    m8a_30b_evBoxOk 6 ⟨5451, 5579, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_216 :
    m8a_30b_evBoxOk 6 ⟨5579, 5707, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_217 :
    m8a_30b_evBoxOk 6 ⟨5707, 5835, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_218 :
    m8a_30b_evBoxOk 6 ⟨5835, 5963, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_219 :
    m8a_30b_evBoxOk 6 ⟨5963, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_30b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      1123 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      7 1 (m8a_30b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_59 <|
  hr
private theorem m8a_30b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      1363 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      1123 128 (m8a_30b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_119 <|
  hr
private theorem m8a_30b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      2315 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      1363 128 (m8a_30b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_179 <|
  hr
private theorem m8a_30b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      2315 128 m8a_30b_ev6_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_30b_ev6_219 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_30b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_30b_m11 m8a_30b_m12 m8a_30b_m22
      m8a_30b_m11Col m8a_30b_m12Col m8a_30b_m22Col
      m8a_30b_hsI m8a_30b_hσI m8a_30b_heI
      6 48 1
      7 1 m8a_30b_ev6_boxes = true :=
  m8a_30b_ev6_ok_s0 <|
  m8a_30b_ev6_ok_s1 <|
  m8a_30b_ev6_ok_s2 <|
  m8a_30b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
