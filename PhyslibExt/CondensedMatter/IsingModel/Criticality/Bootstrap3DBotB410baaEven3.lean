/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410baaCore

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.3725,1.37375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_10baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10baa_ev6_0 :
    b4_10baa_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_1 :
    b4_10baa_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_2 :
    b4_10baa_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_3 :
    b4_10baa_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_4 :
    b4_10baa_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_5 :
    b4_10baa_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_6 :
    b4_10baa_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_7 :
    b4_10baa_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_8 :
    b4_10baa_evBoxOk 6 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_9 :
    b4_10baa_evBoxOk 6 ⟨915, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_10 :
    b4_10baa_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_11 :
    b4_10baa_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_12 :
    b4_10baa_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_13 :
    b4_10baa_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_14 :
    b4_10baa_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_15 :
    b4_10baa_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_16 :
    b4_10baa_evBoxOk 6 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_17 :
    b4_10baa_evBoxOk 6 ⟨947, 951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_18 :
    b4_10baa_evBoxOk 6 ⟨951, 955, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_19 :
    b4_10baa_evBoxOk 6 ⟨955, 959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_20 :
    b4_10baa_evBoxOk 6 ⟨959, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_21 :
    b4_10baa_evBoxOk 6 ⟨963, 967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_22 :
    b4_10baa_evBoxOk 6 ⟨967, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_23 :
    b4_10baa_evBoxOk 6 ⟨971, 975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_24 :
    b4_10baa_evBoxOk 6 ⟨975, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_25 :
    b4_10baa_evBoxOk 6 ⟨983, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_26 :
    b4_10baa_evBoxOk 6 ⟨991, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_27 :
    b4_10baa_evBoxOk 6 ⟨999, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_28 :
    b4_10baa_evBoxOk 6 ⟨1007, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_29 :
    b4_10baa_evBoxOk 6 ⟨1015, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_30 :
    b4_10baa_evBoxOk 6 ⟨1023, 1031, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_31 :
    b4_10baa_evBoxOk 6 ⟨1031, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_32 :
    b4_10baa_evBoxOk 6 ⟨1039, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_33 :
    b4_10baa_evBoxOk 6 ⟨1047, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_34 :
    b4_10baa_evBoxOk 6 ⟨1055, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_35 :
    b4_10baa_evBoxOk 6 ⟨1063, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_36 :
    b4_10baa_evBoxOk 6 ⟨1071, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_37 :
    b4_10baa_evBoxOk 6 ⟨1079, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_38 :
    b4_10baa_evBoxOk 6 ⟨1087, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_39 :
    b4_10baa_evBoxOk 6 ⟨1095, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_40 :
    b4_10baa_evBoxOk 6 ⟨1103, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_41 :
    b4_10baa_evBoxOk 6 ⟨1111, 1115, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_42 :
    b4_10baa_evBoxOk 6 ⟨1115, 1119, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_43 :
    b4_10baa_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_44 :
    b4_10baa_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_45 :
    b4_10baa_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_46 :
    b4_10baa_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_47 :
    b4_10baa_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_48 :
    b4_10baa_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_49 :
    b4_10baa_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_50 :
    b4_10baa_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_51 :
    b4_10baa_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_52 :
    b4_10baa_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_53 :
    b4_10baa_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_54 :
    b4_10baa_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_55 :
    b4_10baa_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_56 :
    b4_10baa_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_57 :
    b4_10baa_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_58 :
    b4_10baa_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_59 :
    b4_10baa_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_60 :
    b4_10baa_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_61 :
    b4_10baa_evBoxOk 6 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_62 :
    b4_10baa_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_63 :
    b4_10baa_evBoxOk 6 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_64 :
    b4_10baa_evBoxOk 6 ⟨1203, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_65 :
    b4_10baa_evBoxOk 6 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_66 :
    b4_10baa_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_67 :
    b4_10baa_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_68 :
    b4_10baa_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_69 :
    b4_10baa_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_70 :
    b4_10baa_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_71 :
    b4_10baa_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_72 :
    b4_10baa_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_73 :
    b4_10baa_evBoxOk 6 ⟨1221, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_74 :
    b4_10baa_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_75 :
    b4_10baa_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_76 :
    b4_10baa_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_77 :
    b4_10baa_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_78 :
    b4_10baa_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_79 :
    b4_10baa_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_80 :
    b4_10baa_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_81 :
    b4_10baa_evBoxOk 6 ⟨1237, 1239, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_82 :
    b4_10baa_evBoxOk 6 ⟨1239, 1241, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_83 :
    b4_10baa_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_84 :
    b4_10baa_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_85 :
    b4_10baa_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_86 :
    b4_10baa_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_87 :
    b4_10baa_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_88 :
    b4_10baa_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_89 :
    b4_10baa_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_90 :
    b4_10baa_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_91 :
    b4_10baa_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_92 :
    b4_10baa_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_93 :
    b4_10baa_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_94 :
    b4_10baa_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_95 :
    b4_10baa_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_96 :
    b4_10baa_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_97 :
    b4_10baa_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_98 :
    b4_10baa_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_99 :
    b4_10baa_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_100 :
    b4_10baa_evBoxOk 6 ⟨1258, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_101 :
    b4_10baa_evBoxOk 6 ⟨1259, 1260, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_102 :
    b4_10baa_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_103 :
    b4_10baa_evBoxOk 6 ⟨1261, 1263, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_104 :
    b4_10baa_evBoxOk 6 ⟨1263, 1265, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_105 :
    b4_10baa_evBoxOk 6 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_106 :
    b4_10baa_evBoxOk 6 ⟨1267, 1269, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_107 :
    b4_10baa_evBoxOk 6 ⟨1269, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_108 :
    b4_10baa_evBoxOk 6 ⟨1271, 1273, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_109 :
    b4_10baa_evBoxOk 6 ⟨1273, 1275, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_110 :
    b4_10baa_evBoxOk 6 ⟨1275, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_111 :
    b4_10baa_evBoxOk 6 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_112 :
    b4_10baa_evBoxOk 6 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_113 :
    b4_10baa_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_114 :
    b4_10baa_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_115 :
    b4_10baa_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_116 :
    b4_10baa_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_117 :
    b4_10baa_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_118 :
    b4_10baa_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_119 :
    b4_10baa_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_120 :
    b4_10baa_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_121 :
    b4_10baa_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_122 :
    b4_10baa_evBoxOk 6 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_123 :
    b4_10baa_evBoxOk 6 ⟨1301, 1305, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_124 :
    b4_10baa_evBoxOk 6 ⟨1305, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_125 :
    b4_10baa_evBoxOk 6 ⟨1309, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_126 :
    b4_10baa_evBoxOk 6 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_127 :
    b4_10baa_evBoxOk 6 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_128 :
    b4_10baa_evBoxOk 6 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_129 :
    b4_10baa_evBoxOk 6 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_130 :
    b4_10baa_evBoxOk 6 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_131 :
    b4_10baa_evBoxOk 6 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_132 :
    b4_10baa_evBoxOk 6 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_133 :
    b4_10baa_evBoxOk 6 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_134 :
    b4_10baa_evBoxOk 6 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_135 :
    b4_10baa_evBoxOk 6 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_136 :
    b4_10baa_evBoxOk 6 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_137 :
    b4_10baa_evBoxOk 6 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_138 :
    b4_10baa_evBoxOk 6 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_139 :
    b4_10baa_evBoxOk 6 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_140 :
    b4_10baa_evBoxOk 6 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_141 :
    b4_10baa_evBoxOk 6 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_142 :
    b4_10baa_evBoxOk 6 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_143 :
    b4_10baa_evBoxOk 6 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_144 :
    b4_10baa_evBoxOk 6 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_145 :
    b4_10baa_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_146 :
    b4_10baa_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_147 :
    b4_10baa_evBoxOk 6 ⟨1397, 1401, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_148 :
    b4_10baa_evBoxOk 6 ⟨1401, 1405, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_149 :
    b4_10baa_evBoxOk 6 ⟨1405, 1409, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_150 :
    b4_10baa_evBoxOk 6 ⟨1409, 1413, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_151 :
    b4_10baa_evBoxOk 6 ⟨1413, 1417, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_152 :
    b4_10baa_evBoxOk 6 ⟨1417, 1421, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_153 :
    b4_10baa_evBoxOk 6 ⟨1421, 1429, 128, 19, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_154 :
    b4_10baa_evBoxOk 6 ⟨1429, 1437, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_155 :
    b4_10baa_evBoxOk 6 ⟨1437, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_156 :
    b4_10baa_evBoxOk 6 ⟨1445, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_157 :
    b4_10baa_evBoxOk 6 ⟨1453, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_158 :
    b4_10baa_evBoxOk 6 ⟨1461, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_159 :
    b4_10baa_evBoxOk 6 ⟨1469, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_160 :
    b4_10baa_evBoxOk 6 ⟨1477, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_161 :
    b4_10baa_evBoxOk 6 ⟨1485, 1493, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_162 :
    b4_10baa_evBoxOk 6 ⟨1493, 1501, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_163 :
    b4_10baa_evBoxOk 6 ⟨1501, 1509, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_164 :
    b4_10baa_evBoxOk 6 ⟨1509, 1517, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_165 :
    b4_10baa_evBoxOk 6 ⟨1517, 1525, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_166 :
    b4_10baa_evBoxOk 6 ⟨1525, 1533, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_167 :
    b4_10baa_evBoxOk 6 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_168 :
    b4_10baa_evBoxOk 6 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_169 :
    b4_10baa_evBoxOk 6 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_170 :
    b4_10baa_evBoxOk 6 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_171 :
    b4_10baa_evBoxOk 6 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_172 :
    b4_10baa_evBoxOk 6 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_173 :
    b4_10baa_evBoxOk 6 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_174 :
    b4_10baa_evBoxOk 6 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_175 :
    b4_10baa_evBoxOk 6 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_176 :
    b4_10baa_evBoxOk 6 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_177 :
    b4_10baa_evBoxOk 6 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_178 :
    b4_10baa_evBoxOk 6 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_179 :
    b4_10baa_evBoxOk 6 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_180 :
    b4_10baa_evBoxOk 6 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_181 :
    b4_10baa_evBoxOk 6 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_182 :
    b4_10baa_evBoxOk 6 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_183 :
    b4_10baa_evBoxOk 6 ⟨1661, 1669, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_184 :
    b4_10baa_evBoxOk 6 ⟨1669, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_185 :
    b4_10baa_evBoxOk 6 ⟨1677, 1685, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_186 :
    b4_10baa_evBoxOk 6 ⟨1685, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_187 :
    b4_10baa_evBoxOk 6 ⟨1693, 1701, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_188 :
    b4_10baa_evBoxOk 6 ⟨1701, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_189 :
    b4_10baa_evBoxOk 6 ⟨1709, 1717, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_190 :
    b4_10baa_evBoxOk 6 ⟨1717, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_191 :
    b4_10baa_evBoxOk 6 ⟨1725, 1733, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_192 :
    b4_10baa_evBoxOk 6 ⟨1733, 1741, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_193 :
    b4_10baa_evBoxOk 6 ⟨1741, 1749, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_194 :
    b4_10baa_evBoxOk 6 ⟨1749, 1757, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_195 :
    b4_10baa_evBoxOk 6 ⟨1757, 1765, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_196 :
    b4_10baa_evBoxOk 6 ⟨1765, 1781, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_197 :
    b4_10baa_evBoxOk 6 ⟨1781, 1797, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_198 :
    b4_10baa_evBoxOk 6 ⟨1797, 1813, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_199 :
    b4_10baa_evBoxOk 6 ⟨1813, 1829, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_200 :
    b4_10baa_evBoxOk 6 ⟨1829, 1845, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_201 :
    b4_10baa_evBoxOk 6 ⟨1845, 1861, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_202 :
    b4_10baa_evBoxOk 6 ⟨1861, 1877, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_203 :
    b4_10baa_evBoxOk 6 ⟨1877, 1893, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_204 :
    b4_10baa_evBoxOk 6 ⟨1893, 1909, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_205 :
    b4_10baa_evBoxOk 6 ⟨1909, 1925, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_206 :
    b4_10baa_evBoxOk 6 ⟨1925, 1941, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_207 :
    b4_10baa_evBoxOk 6 ⟨1941, 1957, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_208 :
    b4_10baa_evBoxOk 6 ⟨1957, 1973, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_209 :
    b4_10baa_evBoxOk 6 ⟨1973, 1989, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_210 :
    b4_10baa_evBoxOk 6 ⟨1989, 2005, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_211 :
    b4_10baa_evBoxOk 6 ⟨2005, 2021, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_212 :
    b4_10baa_evBoxOk 6 ⟨2021, 2037, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_213 :
    b4_10baa_evBoxOk 6 ⟨2037, 2053, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_214 :
    b4_10baa_evBoxOk 6 ⟨2053, 2069, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_215 :
    b4_10baa_evBoxOk 6 ⟨2069, 2085, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_216 :
    b4_10baa_evBoxOk 6 ⟨2085, 2101, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_217 :
    b4_10baa_evBoxOk 6 ⟨2101, 2117, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_218 :
    b4_10baa_evBoxOk 6 ⟨2117, 2133, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_219 :
    b4_10baa_evBoxOk 6 ⟨2133, 2165, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_220 :
    b4_10baa_evBoxOk 6 ⟨2165, 2197, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_221 :
    b4_10baa_evBoxOk 6 ⟨2197, 2229, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_222 :
    b4_10baa_evBoxOk 6 ⟨2229, 2261, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_223 :
    b4_10baa_evBoxOk 6 ⟨2261, 2293, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_224 :
    b4_10baa_evBoxOk 6 ⟨2293, 2325, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_225 :
    b4_10baa_evBoxOk 6 ⟨2325, 2357, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_226 :
    b4_10baa_evBoxOk 6 ⟨2357, 2389, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_227 :
    b4_10baa_evBoxOk 6 ⟨2389, 2421, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_228 :
    b4_10baa_evBoxOk 6 ⟨2421, 2453, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_229 :
    b4_10baa_evBoxOk 6 ⟨2453, 2485, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_230 :
    b4_10baa_evBoxOk 6 ⟨2485, 2517, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_231 :
    b4_10baa_evBoxOk 6 ⟨2517, 2549, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_232 :
    b4_10baa_evBoxOk 6 ⟨2549, 2581, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_233 :
    b4_10baa_evBoxOk 6 ⟨2581, 2613, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_234 :
    b4_10baa_evBoxOk 6 ⟨2613, 2645, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_235 :
    b4_10baa_evBoxOk 6 ⟨2645, 2677, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_236 :
    b4_10baa_evBoxOk 6 ⟨2677, 2709, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_237 :
    b4_10baa_evBoxOk 6 ⟨2709, 2741, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_238 :
    b4_10baa_evBoxOk 6 ⟨2741, 2773, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_239 :
    b4_10baa_evBoxOk 6 ⟨2773, 2837, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_240 :
    b4_10baa_evBoxOk 6 ⟨2837, 2901, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_241 :
    b4_10baa_evBoxOk 6 ⟨2901, 2965, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_242 :
    b4_10baa_evBoxOk 6 ⟨2965, 3029, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_243 :
    b4_10baa_evBoxOk 6 ⟨3029, 3093, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_244 :
    b4_10baa_evBoxOk 6 ⟨3093, 3157, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_245 :
    b4_10baa_evBoxOk 6 ⟨3157, 3221, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_246 :
    b4_10baa_evBoxOk 6 ⟨3221, 3285, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_247 :
    b4_10baa_evBoxOk 6 ⟨3285, 3349, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_248 :
    b4_10baa_evBoxOk 6 ⟨3349, 3413, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_249 :
    b4_10baa_evBoxOk 6 ⟨3413, 3477, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_250 :
    b4_10baa_evBoxOk 6 ⟨3477, 3541, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_251 :
    b4_10baa_evBoxOk 6 ⟨3541, 3605, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_252 :
    b4_10baa_evBoxOk 6 ⟨3605, 3669, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_253 :
    b4_10baa_evBoxOk 6 ⟨3669, 3733, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_254 :
    b4_10baa_evBoxOk 6 ⟨3733, 3797, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_255 :
    b4_10baa_evBoxOk 6 ⟨3797, 3861, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_256 :
    b4_10baa_evBoxOk 6 ⟨3861, 3925, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_257 :
    b4_10baa_evBoxOk 6 ⟨3925, 3989, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_258 :
    b4_10baa_evBoxOk 6 ⟨3989, 4053, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_259 :
    b4_10baa_evBoxOk 6 ⟨4053, 4181, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_260 :
    b4_10baa_evBoxOk 6 ⟨4181, 4309, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_261 :
    b4_10baa_evBoxOk 6 ⟨4309, 4437, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_262 :
    b4_10baa_evBoxOk 6 ⟨4437, 4565, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_263 :
    b4_10baa_evBoxOk 6 ⟨4565, 4693, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_264 :
    b4_10baa_evBoxOk 6 ⟨4693, 4821, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_265 :
    b4_10baa_evBoxOk 6 ⟨4821, 4949, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_266 :
    b4_10baa_evBoxOk 6 ⟨4949, 5077, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_267 :
    b4_10baa_evBoxOk 6 ⟨5077, 5205, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_268 :
    b4_10baa_evBoxOk 6 ⟨5205, 5333, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_269 :
    b4_10baa_evBoxOk 6 ⟨5333, 5461, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_270 :
    b4_10baa_evBoxOk 6 ⟨5461, 5589, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_271 :
    b4_10baa_evBoxOk 6 ⟨5589, 5717, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_272 :
    b4_10baa_evBoxOk 6 ⟨5717, 5845, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_273 :
    b4_10baa_evBoxOk 6 ⟨5845, 5973, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_274 :
    b4_10baa_evBoxOk 6 ⟨5973, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10baa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      1187 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      7 1 (b4_10baa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_59 <|
  hr
private theorem b4_10baa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      1295 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      1187 128 (b4_10baa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_119 <|
  hr
private theorem b4_10baa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      1637 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      1295 128 (b4_10baa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_179 <|
  hr
private theorem b4_10baa_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      2837 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      1637 128 (b4_10baa_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_239 <|
  hr
private theorem b4_10baa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      2837 128 b4_10baa_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10baa_ev6_274 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_10baa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10baa_m11 b4_10baa_m12 b4_10baa_m22
      b4_10baa_m11Col b4_10baa_m12Col b4_10baa_m22Col
      b4_10baa_hsI b4_10baa_hσI b4_10baa_heI
      6 48 1
      7 1 b4_10baa_ev6_boxes = true :=
  b4_10baa_ev6_ok_s0 <|
  b4_10baa_ev6_ok_s1 <|
  b4_10baa_ev6_ok_s2 <|
  b4_10baa_ev6_ok_s3 <|
  b4_10baa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
