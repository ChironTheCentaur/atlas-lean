/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410aaCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.37,1.3725]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_10aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10aa_ev6_0 :
    b4_10aa_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_1 :
    b4_10aa_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_2 :
    b4_10aa_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_3 :
    b4_10aa_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_4 :
    b4_10aa_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_5 :
    b4_10aa_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_6 :
    b4_10aa_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_7 :
    b4_10aa_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_8 :
    b4_10aa_evBoxOk 6 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_9 :
    b4_10aa_evBoxOk 6 ⟨915, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_10 :
    b4_10aa_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_11 :
    b4_10aa_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_12 :
    b4_10aa_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_13 :
    b4_10aa_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_14 :
    b4_10aa_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_15 :
    b4_10aa_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_16 :
    b4_10aa_evBoxOk 6 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_17 :
    b4_10aa_evBoxOk 6 ⟨947, 951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_18 :
    b4_10aa_evBoxOk 6 ⟨951, 955, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_19 :
    b4_10aa_evBoxOk 6 ⟨955, 959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_20 :
    b4_10aa_evBoxOk 6 ⟨959, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_21 :
    b4_10aa_evBoxOk 6 ⟨963, 967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_22 :
    b4_10aa_evBoxOk 6 ⟨967, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_23 :
    b4_10aa_evBoxOk 6 ⟨971, 975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_24 :
    b4_10aa_evBoxOk 6 ⟨975, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_25 :
    b4_10aa_evBoxOk 6 ⟨983, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_26 :
    b4_10aa_evBoxOk 6 ⟨991, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_27 :
    b4_10aa_evBoxOk 6 ⟨999, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_28 :
    b4_10aa_evBoxOk 6 ⟨1007, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_29 :
    b4_10aa_evBoxOk 6 ⟨1015, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_30 :
    b4_10aa_evBoxOk 6 ⟨1023, 1031, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_31 :
    b4_10aa_evBoxOk 6 ⟨1031, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_32 :
    b4_10aa_evBoxOk 6 ⟨1039, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_33 :
    b4_10aa_evBoxOk 6 ⟨1047, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_34 :
    b4_10aa_evBoxOk 6 ⟨1055, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_35 :
    b4_10aa_evBoxOk 6 ⟨1063, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_36 :
    b4_10aa_evBoxOk 6 ⟨1071, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_37 :
    b4_10aa_evBoxOk 6 ⟨1079, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_38 :
    b4_10aa_evBoxOk 6 ⟨1087, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_39 :
    b4_10aa_evBoxOk 6 ⟨1095, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_40 :
    b4_10aa_evBoxOk 6 ⟨1103, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_41 :
    b4_10aa_evBoxOk 6 ⟨1111, 1115, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_42 :
    b4_10aa_evBoxOk 6 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_43 :
    b4_10aa_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_44 :
    b4_10aa_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_45 :
    b4_10aa_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_46 :
    b4_10aa_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_47 :
    b4_10aa_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_48 :
    b4_10aa_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_49 :
    b4_10aa_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_50 :
    b4_10aa_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_51 :
    b4_10aa_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_52 :
    b4_10aa_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_53 :
    b4_10aa_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_54 :
    b4_10aa_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_55 :
    b4_10aa_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_56 :
    b4_10aa_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_57 :
    b4_10aa_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_58 :
    b4_10aa_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_59 :
    b4_10aa_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_60 :
    b4_10aa_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_61 :
    b4_10aa_evBoxOk 6 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_62 :
    b4_10aa_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_63 :
    b4_10aa_evBoxOk 6 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_64 :
    b4_10aa_evBoxOk 6 ⟨1203, 1207, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_65 :
    b4_10aa_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_66 :
    b4_10aa_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_67 :
    b4_10aa_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_68 :
    b4_10aa_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_69 :
    b4_10aa_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_70 :
    b4_10aa_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_71 :
    b4_10aa_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_72 :
    b4_10aa_evBoxOk 6 ⟨1221, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_73 :
    b4_10aa_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_74 :
    b4_10aa_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_75 :
    b4_10aa_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_76 :
    b4_10aa_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_77 :
    b4_10aa_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_78 :
    b4_10aa_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_79 :
    b4_10aa_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_80 :
    b4_10aa_evBoxOk 6 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_81 :
    b4_10aa_evBoxOk 6 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_82 :
    b4_10aa_evBoxOk 6 ⟨1241, 1243, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_83 :
    b4_10aa_evBoxOk 6 ⟨1243, 1245, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_84 :
    b4_10aa_evBoxOk 6 ⟨1245, 1247, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_85 :
    b4_10aa_evBoxOk 6 ⟨1247, 1249, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_86 :
    b4_10aa_evBoxOk 6 ⟨1249, 1251, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_87 :
    b4_10aa_evBoxOk 6 ⟨1251, 1253, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_88 :
    b4_10aa_evBoxOk 6 ⟨1253, 1255, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_89 :
    b4_10aa_evBoxOk 6 ⟨1255, 1257, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_90 :
    b4_10aa_evBoxOk 6 ⟨1257, 1259, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_91 :
    b4_10aa_evBoxOk 6 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_92 :
    b4_10aa_evBoxOk 6 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_93 :
    b4_10aa_evBoxOk 6 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_94 :
    b4_10aa_evBoxOk 6 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_95 :
    b4_10aa_evBoxOk 6 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_96 :
    b4_10aa_evBoxOk 6 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_97 :
    b4_10aa_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_98 :
    b4_10aa_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_99 :
    b4_10aa_evBoxOk 6 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_100 :
    b4_10aa_evBoxOk 6 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_101 :
    b4_10aa_evBoxOk 6 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_102 :
    b4_10aa_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_103 :
    b4_10aa_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_104 :
    b4_10aa_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_105 :
    b4_10aa_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_106 :
    b4_10aa_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_107 :
    b4_10aa_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_108 :
    b4_10aa_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_109 :
    b4_10aa_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_110 :
    b4_10aa_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_111 :
    b4_10aa_evBoxOk 6 ⟨1299, 1303, 128, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_112 :
    b4_10aa_evBoxOk 6 ⟨1303, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_113 :
    b4_10aa_evBoxOk 6 ⟨1307, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_114 :
    b4_10aa_evBoxOk 6 ⟨1311, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_115 :
    b4_10aa_evBoxOk 6 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_116 :
    b4_10aa_evBoxOk 6 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_117 :
    b4_10aa_evBoxOk 6 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_118 :
    b4_10aa_evBoxOk 6 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_119 :
    b4_10aa_evBoxOk 6 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_120 :
    b4_10aa_evBoxOk 6 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_121 :
    b4_10aa_evBoxOk 6 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_122 :
    b4_10aa_evBoxOk 6 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_123 :
    b4_10aa_evBoxOk 6 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_124 :
    b4_10aa_evBoxOk 6 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_125 :
    b4_10aa_evBoxOk 6 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_126 :
    b4_10aa_evBoxOk 6 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_127 :
    b4_10aa_evBoxOk 6 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_128 :
    b4_10aa_evBoxOk 6 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_129 :
    b4_10aa_evBoxOk 6 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_130 :
    b4_10aa_evBoxOk 6 ⟨1375, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_131 :
    b4_10aa_evBoxOk 6 ⟨1379, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_132 :
    b4_10aa_evBoxOk 6 ⟨1383, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_133 :
    b4_10aa_evBoxOk 6 ⟨1387, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_134 :
    b4_10aa_evBoxOk 6 ⟨1391, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_135 :
    b4_10aa_evBoxOk 6 ⟨1395, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_136 :
    b4_10aa_evBoxOk 6 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_137 :
    b4_10aa_evBoxOk 6 ⟨1403, 1407, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_138 :
    b4_10aa_evBoxOk 6 ⟨1407, 1411, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_139 :
    b4_10aa_evBoxOk 6 ⟨1411, 1415, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_140 :
    b4_10aa_evBoxOk 6 ⟨1415, 1419, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_141 :
    b4_10aa_evBoxOk 6 ⟨1419, 1427, 128, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_142 :
    b4_10aa_evBoxOk 6 ⟨1427, 1435, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_143 :
    b4_10aa_evBoxOk 6 ⟨1435, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_144 :
    b4_10aa_evBoxOk 6 ⟨1443, 1451, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_145 :
    b4_10aa_evBoxOk 6 ⟨1451, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_146 :
    b4_10aa_evBoxOk 6 ⟨1459, 1467, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_147 :
    b4_10aa_evBoxOk 6 ⟨1467, 1475, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_148 :
    b4_10aa_evBoxOk 6 ⟨1475, 1483, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_149 :
    b4_10aa_evBoxOk 6 ⟨1483, 1491, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_150 :
    b4_10aa_evBoxOk 6 ⟨1491, 1499, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_151 :
    b4_10aa_evBoxOk 6 ⟨1499, 1507, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_152 :
    b4_10aa_evBoxOk 6 ⟨1507, 1515, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_153 :
    b4_10aa_evBoxOk 6 ⟨1515, 1523, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_154 :
    b4_10aa_evBoxOk 6 ⟨1523, 1531, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_155 :
    b4_10aa_evBoxOk 6 ⟨1531, 1539, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_156 :
    b4_10aa_evBoxOk 6 ⟨1539, 1547, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_157 :
    b4_10aa_evBoxOk 6 ⟨1547, 1555, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_158 :
    b4_10aa_evBoxOk 6 ⟨1555, 1563, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_159 :
    b4_10aa_evBoxOk 6 ⟨1563, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_160 :
    b4_10aa_evBoxOk 6 ⟨1571, 1579, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_161 :
    b4_10aa_evBoxOk 6 ⟨1579, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_162 :
    b4_10aa_evBoxOk 6 ⟨1587, 1595, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_163 :
    b4_10aa_evBoxOk 6 ⟨1595, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_164 :
    b4_10aa_evBoxOk 6 ⟨1603, 1611, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_165 :
    b4_10aa_evBoxOk 6 ⟨1611, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_166 :
    b4_10aa_evBoxOk 6 ⟨1619, 1627, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_167 :
    b4_10aa_evBoxOk 6 ⟨1627, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_168 :
    b4_10aa_evBoxOk 6 ⟨1635, 1643, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_169 :
    b4_10aa_evBoxOk 6 ⟨1643, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_170 :
    b4_10aa_evBoxOk 6 ⟨1651, 1659, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_171 :
    b4_10aa_evBoxOk 6 ⟨1659, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_172 :
    b4_10aa_evBoxOk 6 ⟨1667, 1675, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_173 :
    b4_10aa_evBoxOk 6 ⟨1675, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_174 :
    b4_10aa_evBoxOk 6 ⟨1683, 1691, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_175 :
    b4_10aa_evBoxOk 6 ⟨1691, 1699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_176 :
    b4_10aa_evBoxOk 6 ⟨1699, 1707, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_177 :
    b4_10aa_evBoxOk 6 ⟨1707, 1715, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_178 :
    b4_10aa_evBoxOk 6 ⟨1715, 1723, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_179 :
    b4_10aa_evBoxOk 6 ⟨1723, 1731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_180 :
    b4_10aa_evBoxOk 6 ⟨1731, 1739, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_181 :
    b4_10aa_evBoxOk 6 ⟨1739, 1747, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_182 :
    b4_10aa_evBoxOk 6 ⟨1747, 1755, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_183 :
    b4_10aa_evBoxOk 6 ⟨1755, 1763, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_184 :
    b4_10aa_evBoxOk 6 ⟨1763, 1779, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_185 :
    b4_10aa_evBoxOk 6 ⟨1779, 1795, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_186 :
    b4_10aa_evBoxOk 6 ⟨1795, 1811, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_187 :
    b4_10aa_evBoxOk 6 ⟨1811, 1827, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_188 :
    b4_10aa_evBoxOk 6 ⟨1827, 1843, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_189 :
    b4_10aa_evBoxOk 6 ⟨1843, 1859, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_190 :
    b4_10aa_evBoxOk 6 ⟨1859, 1875, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_191 :
    b4_10aa_evBoxOk 6 ⟨1875, 1891, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_192 :
    b4_10aa_evBoxOk 6 ⟨1891, 1907, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_193 :
    b4_10aa_evBoxOk 6 ⟨1907, 1923, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_194 :
    b4_10aa_evBoxOk 6 ⟨1923, 1939, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_195 :
    b4_10aa_evBoxOk 6 ⟨1939, 1955, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_196 :
    b4_10aa_evBoxOk 6 ⟨1955, 1971, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_197 :
    b4_10aa_evBoxOk 6 ⟨1971, 1987, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_198 :
    b4_10aa_evBoxOk 6 ⟨1987, 2003, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_199 :
    b4_10aa_evBoxOk 6 ⟨2003, 2019, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_200 :
    b4_10aa_evBoxOk 6 ⟨2019, 2035, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_201 :
    b4_10aa_evBoxOk 6 ⟨2035, 2051, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_202 :
    b4_10aa_evBoxOk 6 ⟨2051, 2067, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_203 :
    b4_10aa_evBoxOk 6 ⟨2067, 2083, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_204 :
    b4_10aa_evBoxOk 6 ⟨2083, 2099, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_205 :
    b4_10aa_evBoxOk 6 ⟨2099, 2115, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_206 :
    b4_10aa_evBoxOk 6 ⟨2115, 2131, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_207 :
    b4_10aa_evBoxOk 6 ⟨2131, 2163, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_208 :
    b4_10aa_evBoxOk 6 ⟨2163, 2195, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_209 :
    b4_10aa_evBoxOk 6 ⟨2195, 2227, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_210 :
    b4_10aa_evBoxOk 6 ⟨2227, 2259, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_211 :
    b4_10aa_evBoxOk 6 ⟨2259, 2291, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_212 :
    b4_10aa_evBoxOk 6 ⟨2291, 2323, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_213 :
    b4_10aa_evBoxOk 6 ⟨2323, 2355, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_214 :
    b4_10aa_evBoxOk 6 ⟨2355, 2387, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_215 :
    b4_10aa_evBoxOk 6 ⟨2387, 2419, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_216 :
    b4_10aa_evBoxOk 6 ⟨2419, 2451, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_217 :
    b4_10aa_evBoxOk 6 ⟨2451, 2483, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_218 :
    b4_10aa_evBoxOk 6 ⟨2483, 2515, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_219 :
    b4_10aa_evBoxOk 6 ⟨2515, 2547, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_220 :
    b4_10aa_evBoxOk 6 ⟨2547, 2579, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_221 :
    b4_10aa_evBoxOk 6 ⟨2579, 2611, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_222 :
    b4_10aa_evBoxOk 6 ⟨2611, 2643, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_223 :
    b4_10aa_evBoxOk 6 ⟨2643, 2675, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_224 :
    b4_10aa_evBoxOk 6 ⟨2675, 2707, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_225 :
    b4_10aa_evBoxOk 6 ⟨2707, 2739, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_226 :
    b4_10aa_evBoxOk 6 ⟨2739, 2771, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_227 :
    b4_10aa_evBoxOk 6 ⟨2771, 2835, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_228 :
    b4_10aa_evBoxOk 6 ⟨2835, 2899, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_229 :
    b4_10aa_evBoxOk 6 ⟨2899, 2963, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_230 :
    b4_10aa_evBoxOk 6 ⟨2963, 3027, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_231 :
    b4_10aa_evBoxOk 6 ⟨3027, 3091, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_232 :
    b4_10aa_evBoxOk 6 ⟨3091, 3155, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_233 :
    b4_10aa_evBoxOk 6 ⟨3155, 3219, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_234 :
    b4_10aa_evBoxOk 6 ⟨3219, 3283, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_235 :
    b4_10aa_evBoxOk 6 ⟨3283, 3347, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_236 :
    b4_10aa_evBoxOk 6 ⟨3347, 3411, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_237 :
    b4_10aa_evBoxOk 6 ⟨3411, 3475, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_238 :
    b4_10aa_evBoxOk 6 ⟨3475, 3539, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_239 :
    b4_10aa_evBoxOk 6 ⟨3539, 3603, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_240 :
    b4_10aa_evBoxOk 6 ⟨3603, 3667, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_241 :
    b4_10aa_evBoxOk 6 ⟨3667, 3731, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_242 :
    b4_10aa_evBoxOk 6 ⟨3731, 3795, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_243 :
    b4_10aa_evBoxOk 6 ⟨3795, 3859, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_244 :
    b4_10aa_evBoxOk 6 ⟨3859, 3923, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_245 :
    b4_10aa_evBoxOk 6 ⟨3923, 3987, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_246 :
    b4_10aa_evBoxOk 6 ⟨3987, 4051, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_247 :
    b4_10aa_evBoxOk 6 ⟨4051, 4179, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_248 :
    b4_10aa_evBoxOk 6 ⟨4179, 4307, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_249 :
    b4_10aa_evBoxOk 6 ⟨4307, 4435, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_250 :
    b4_10aa_evBoxOk 6 ⟨4435, 4563, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_251 :
    b4_10aa_evBoxOk 6 ⟨4563, 4691, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_252 :
    b4_10aa_evBoxOk 6 ⟨4691, 4819, 128, 6, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_253 :
    b4_10aa_evBoxOk 6 ⟨4819, 4947, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_254 :
    b4_10aa_evBoxOk 6 ⟨4947, 5075, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_255 :
    b4_10aa_evBoxOk 6 ⟨5075, 5203, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_256 :
    b4_10aa_evBoxOk 6 ⟨5203, 5331, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_257 :
    b4_10aa_evBoxOk 6 ⟨5331, 5459, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_258 :
    b4_10aa_evBoxOk 6 ⟨5459, 5587, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_259 :
    b4_10aa_evBoxOk 6 ⟨5587, 5715, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_260 :
    b4_10aa_evBoxOk 6 ⟨5715, 5843, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_261 :
    b4_10aa_evBoxOk 6 ⟨5843, 5971, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_262 :
    b4_10aa_evBoxOk 6 ⟨5971, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10aa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      1187 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      7 1 (b4_10aa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_59 <|
  hr
private theorem b4_10aa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      1335 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      1187 128 (b4_10aa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_119 <|
  hr
private theorem b4_10aa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      1731 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      1335 128 (b4_10aa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_179 <|
  hr
private theorem b4_10aa_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      3603 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      1731 128 (b4_10aa_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_239 <|
  hr
private theorem b4_10aa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      3603 128 b4_10aa_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10aa_ev6_262 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_10aa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10aa_m11 b4_10aa_m12 b4_10aa_m22
      b4_10aa_m11Col b4_10aa_m12Col b4_10aa_m22Col
      b4_10aa_hsI b4_10aa_hσI b4_10aa_heI
      6 48 1
      7 1 b4_10aa_ev6_boxes = true :=
  b4_10aa_ev6_ok_s0 <|
  b4_10aa_ev6_ok_s1 <|
  b4_10aa_ev6_ok_s2 <|
  b4_10aa_ev6_ok_s3 <|
  b4_10aa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
