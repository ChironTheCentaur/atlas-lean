/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410babbCore

/-!
# Mixed Even Chunk 3 for `[0.51735,0.5177]x[1.37375,1.375]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b4_10babb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babb_ev6_0 :
    b4_10babb_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_1 :
    b4_10babb_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_2 :
    b4_10babb_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_3 :
    b4_10babb_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_4 :
    b4_10babb_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_5 :
    b4_10babb_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_6 :
    b4_10babb_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_7 :
    b4_10babb_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_8 :
    b4_10babb_evBoxOk 6 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_9 :
    b4_10babb_evBoxOk 6 ⟨915, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_10 :
    b4_10babb_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_11 :
    b4_10babb_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_12 :
    b4_10babb_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_13 :
    b4_10babb_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_14 :
    b4_10babb_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_15 :
    b4_10babb_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_16 :
    b4_10babb_evBoxOk 6 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_17 :
    b4_10babb_evBoxOk 6 ⟨947, 951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_18 :
    b4_10babb_evBoxOk 6 ⟨951, 955, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_19 :
    b4_10babb_evBoxOk 6 ⟨955, 959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_20 :
    b4_10babb_evBoxOk 6 ⟨959, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_21 :
    b4_10babb_evBoxOk 6 ⟨963, 967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_22 :
    b4_10babb_evBoxOk 6 ⟨967, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_23 :
    b4_10babb_evBoxOk 6 ⟨971, 975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_24 :
    b4_10babb_evBoxOk 6 ⟨975, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_25 :
    b4_10babb_evBoxOk 6 ⟨983, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_26 :
    b4_10babb_evBoxOk 6 ⟨991, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_27 :
    b4_10babb_evBoxOk 6 ⟨999, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_28 :
    b4_10babb_evBoxOk 6 ⟨1007, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_29 :
    b4_10babb_evBoxOk 6 ⟨1015, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_30 :
    b4_10babb_evBoxOk 6 ⟨1023, 1031, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_31 :
    b4_10babb_evBoxOk 6 ⟨1031, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_32 :
    b4_10babb_evBoxOk 6 ⟨1039, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_33 :
    b4_10babb_evBoxOk 6 ⟨1047, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_34 :
    b4_10babb_evBoxOk 6 ⟨1055, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_35 :
    b4_10babb_evBoxOk 6 ⟨1063, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_36 :
    b4_10babb_evBoxOk 6 ⟨1071, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_37 :
    b4_10babb_evBoxOk 6 ⟨1079, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_38 :
    b4_10babb_evBoxOk 6 ⟨1087, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_39 :
    b4_10babb_evBoxOk 6 ⟨1095, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_40 :
    b4_10babb_evBoxOk 6 ⟨1103, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_41 :
    b4_10babb_evBoxOk 6 ⟨1111, 1115, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_42 :
    b4_10babb_evBoxOk 6 ⟨1115, 1119, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_43 :
    b4_10babb_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_44 :
    b4_10babb_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_45 :
    b4_10babb_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_46 :
    b4_10babb_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_47 :
    b4_10babb_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_48 :
    b4_10babb_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_49 :
    b4_10babb_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_50 :
    b4_10babb_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_51 :
    b4_10babb_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_52 :
    b4_10babb_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_53 :
    b4_10babb_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_54 :
    b4_10babb_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_55 :
    b4_10babb_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_56 :
    b4_10babb_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_57 :
    b4_10babb_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_58 :
    b4_10babb_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_59 :
    b4_10babb_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_60 :
    b4_10babb_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_61 :
    b4_10babb_evBoxOk 6 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_62 :
    b4_10babb_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_63 :
    b4_10babb_evBoxOk 6 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_64 :
    b4_10babb_evBoxOk 6 ⟨1203, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_65 :
    b4_10babb_evBoxOk 6 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_66 :
    b4_10babb_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_67 :
    b4_10babb_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_68 :
    b4_10babb_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_69 :
    b4_10babb_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_70 :
    b4_10babb_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_71 :
    b4_10babb_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_72 :
    b4_10babb_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_73 :
    b4_10babb_evBoxOk 6 ⟨1221, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_74 :
    b4_10babb_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_75 :
    b4_10babb_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_76 :
    b4_10babb_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_77 :
    b4_10babb_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_78 :
    b4_10babb_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_79 :
    b4_10babb_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_80 :
    b4_10babb_evBoxOk 6 ⟨1235, 1237, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_81 :
    b4_10babb_evBoxOk 6 ⟨1237, 1238, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_82 :
    b4_10babb_evBoxOk 6 ⟨1238, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_83 :
    b4_10babb_evBoxOk 6 ⟨1239, 1240, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_84 :
    b4_10babb_evBoxOk 6 ⟨1240, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_85 :
    b4_10babb_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_86 :
    b4_10babb_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_87 :
    b4_10babb_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_88 :
    b4_10babb_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_89 :
    b4_10babb_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_90 :
    b4_10babb_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_91 :
    b4_10babb_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_92 :
    b4_10babb_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_93 :
    b4_10babb_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_94 :
    b4_10babb_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_95 :
    b4_10babb_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_96 :
    b4_10babb_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_97 :
    b4_10babb_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_98 :
    b4_10babb_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_99 :
    b4_10babb_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_100 :
    b4_10babb_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_101 :
    b4_10babb_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_102 :
    b4_10babb_evBoxOk 6 ⟨1258, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_103 :
    b4_10babb_evBoxOk 6 ⟨1259, 1260, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_104 :
    b4_10babb_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_105 :
    b4_10babb_evBoxOk 6 ⟨1261, 1262, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_106 :
    b4_10babb_evBoxOk 6 ⟨1262, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_107 :
    b4_10babb_evBoxOk 6 ⟨1263, 1264, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_108 :
    b4_10babb_evBoxOk 6 ⟨1264, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_109 :
    b4_10babb_evBoxOk 6 ⟨1265, 1266, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_110 :
    b4_10babb_evBoxOk 6 ⟨633, 634, 64, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_111 :
    b4_10babb_evBoxOk 6 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_112 :
    b4_10babb_evBoxOk 6 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_113 :
    b4_10babb_evBoxOk 6 ⟨636, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_114 :
    b4_10babb_evBoxOk 6 ⟨637, 638, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_115 :
    b4_10babb_evBoxOk 6 ⟨638, 639, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_116 :
    b4_10babb_evBoxOk 6 ⟨639, 640, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_117 :
    b4_10babb_evBoxOk 6 ⟨640, 641, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_118 :
    b4_10babb_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_119 :
    b4_10babb_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_120 :
    b4_10babb_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_121 :
    b4_10babb_evBoxOk 6 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_122 :
    b4_10babb_evBoxOk 6 ⟨645, 646, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_123 :
    b4_10babb_evBoxOk 6 ⟨646, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_124 :
    b4_10babb_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_125 :
    b4_10babb_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_126 :
    b4_10babb_evBoxOk 6 ⟨649, 650, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_127 :
    b4_10babb_evBoxOk 6 ⟨650, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_128 :
    b4_10babb_evBoxOk 6 ⟨651, 652, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_129 :
    b4_10babb_evBoxOk 6 ⟨326, 327, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_130 :
    b4_10babb_evBoxOk 6 ⟨327, 328, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_131 :
    b4_10babb_evBoxOk 6 ⟨328, 329, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_132 :
    b4_10babb_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_133 :
    b4_10babb_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_134 :
    b4_10babb_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_135 :
    b4_10babb_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_136 :
    b4_10babb_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_137 :
    b4_10babb_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_138 :
    b4_10babb_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_139 :
    b4_10babb_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_140 :
    b4_10babb_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_141 :
    b4_10babb_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_142 :
    b4_10babb_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_143 :
    b4_10babb_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_144 :
    b4_10babb_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_145 :
    b4_10babb_evBoxOk 6 ⟨342, 343, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_146 :
    b4_10babb_evBoxOk 6 ⟨343, 344, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_147 :
    b4_10babb_evBoxOk 6 ⟨344, 345, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_148 :
    b4_10babb_evBoxOk 6 ⟨345, 346, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_149 :
    b4_10babb_evBoxOk 6 ⟨346, 347, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_150 :
    b4_10babb_evBoxOk 6 ⟨347, 348, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_151 :
    b4_10babb_evBoxOk 6 ⟨348, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_152 :
    b4_10babb_evBoxOk 6 ⟨349, 350, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_153 :
    b4_10babb_evBoxOk 6 ⟨350, 351, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_154 :
    b4_10babb_evBoxOk 6 ⟨351, 352, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_155 :
    b4_10babb_evBoxOk 6 ⟨352, 353, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_156 :
    b4_10babb_evBoxOk 6 ⟨353, 354, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_157 :
    b4_10babb_evBoxOk 6 ⟨354, 355, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_158 :
    b4_10babb_evBoxOk 6 ⟨355, 356, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_159 :
    b4_10babb_evBoxOk 6 ⟨178, 179, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_160 :
    b4_10babb_evBoxOk 6 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_161 :
    b4_10babb_evBoxOk 6 ⟨180, 181, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_162 :
    b4_10babb_evBoxOk 6 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_163 :
    b4_10babb_evBoxOk 6 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_164 :
    b4_10babb_evBoxOk 6 ⟨183, 184, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_165 :
    b4_10babb_evBoxOk 6 ⟨184, 185, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_166 :
    b4_10babb_evBoxOk 6 ⟨185, 186, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_167 :
    b4_10babb_evBoxOk 6 ⟨186, 187, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_168 :
    b4_10babb_evBoxOk 6 ⟨187, 188, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_169 :
    b4_10babb_evBoxOk 6 ⟨188, 189, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_170 :
    b4_10babb_evBoxOk 6 ⟨189, 190, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_171 :
    b4_10babb_evBoxOk 6 ⟨190, 191, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_172 :
    b4_10babb_evBoxOk 6 ⟨191, 192, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_173 :
    b4_10babb_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_174 :
    b4_10babb_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_175 :
    b4_10babb_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_176 :
    b4_10babb_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_177 :
    b4_10babb_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_178 :
    b4_10babb_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_179 :
    b4_10babb_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_180 :
    b4_10babb_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_181 :
    b4_10babb_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_182 :
    b4_10babb_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_183 :
    b4_10babb_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_184 :
    b4_10babb_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_185 :
    b4_10babb_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_186 :
    b4_10babb_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_187 :
    b4_10babb_evBoxOk 6 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_188 :
    b4_10babb_evBoxOk 6 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_189 :
    b4_10babb_evBoxOk 6 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_190 :
    b4_10babb_evBoxOk 6 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_191 :
    b4_10babb_evBoxOk 6 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_192 :
    b4_10babb_evBoxOk 6 ⟨211, 212, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_193 :
    b4_10babb_evBoxOk 6 ⟨212, 213, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_194 :
    b4_10babb_evBoxOk 6 ⟨213, 214, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_195 :
    b4_10babb_evBoxOk 6 ⟨214, 215, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_196 :
    b4_10babb_evBoxOk 6 ⟨215, 216, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_197 :
    b4_10babb_evBoxOk 6 ⟨216, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_198 :
    b4_10babb_evBoxOk 6 ⟨217, 218, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_199 :
    b4_10babb_evBoxOk 6 ⟨218, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_200 :
    b4_10babb_evBoxOk 6 ⟨219, 220, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_201 :
    b4_10babb_evBoxOk 6 ⟨220, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_202 :
    b4_10babb_evBoxOk 6 ⟨221, 223, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_203 :
    b4_10babb_evBoxOk 6 ⟨223, 225, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_204 :
    b4_10babb_evBoxOk 6 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_205 :
    b4_10babb_evBoxOk 6 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_206 :
    b4_10babb_evBoxOk 6 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_207 :
    b4_10babb_evBoxOk 6 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_208 :
    b4_10babb_evBoxOk 6 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_209 :
    b4_10babb_evBoxOk 6 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_210 :
    b4_10babb_evBoxOk 6 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_211 :
    b4_10babb_evBoxOk 6 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_212 :
    b4_10babb_evBoxOk 6 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_213 :
    b4_10babb_evBoxOk 6 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_214 :
    b4_10babb_evBoxOk 6 ⟨245, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_215 :
    b4_10babb_evBoxOk 6 ⟨247, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_216 :
    b4_10babb_evBoxOk 6 ⟨249, 251, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_217 :
    b4_10babb_evBoxOk 6 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_218 :
    b4_10babb_evBoxOk 6 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_219 :
    b4_10babb_evBoxOk 6 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_220 :
    b4_10babb_evBoxOk 6 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_221 :
    b4_10babb_evBoxOk 6 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_222 :
    b4_10babb_evBoxOk 6 ⟨261, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_223 :
    b4_10babb_evBoxOk 6 ⟨263, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_224 :
    b4_10babb_evBoxOk 6 ⟨265, 269, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_225 :
    b4_10babb_evBoxOk 6 ⟨269, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_226 :
    b4_10babb_evBoxOk 6 ⟨273, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_227 :
    b4_10babb_evBoxOk 6 ⟨277, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_228 :
    b4_10babb_evBoxOk 6 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_229 :
    b4_10babb_evBoxOk 6 ⟨285, 289, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_230 :
    b4_10babb_evBoxOk 6 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_231 :
    b4_10babb_evBoxOk 6 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_232 :
    b4_10babb_evBoxOk 6 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_233 :
    b4_10babb_evBoxOk 6 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_234 :
    b4_10babb_evBoxOk 6 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_235 :
    b4_10babb_evBoxOk 6 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_236 :
    b4_10babb_evBoxOk 6 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_237 :
    b4_10babb_evBoxOk 6 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_238 :
    b4_10babb_evBoxOk 6 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_239 :
    b4_10babb_evBoxOk 6 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_240 :
    b4_10babb_evBoxOk 6 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_241 :
    b4_10babb_evBoxOk 6 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_242 :
    b4_10babb_evBoxOk 6 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_243 :
    b4_10babb_evBoxOk 6 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_244 :
    b4_10babb_evBoxOk 6 ⟨345, 353, 16, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_245 :
    b4_10babb_evBoxOk 6 ⟨353, 361, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_246 :
    b4_10babb_evBoxOk 6 ⟨361, 369, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_247 :
    b4_10babb_evBoxOk 6 ⟨369, 377, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_248 :
    b4_10babb_evBoxOk 6 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_249 :
    b4_10babb_evBoxOk 6 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_250 :
    b4_10babb_evBoxOk 6 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_251 :
    b4_10babb_evBoxOk 6 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_252 :
    b4_10babb_evBoxOk 6 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_253 :
    b4_10babb_evBoxOk 6 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_254 :
    b4_10babb_evBoxOk 6 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_255 :
    b4_10babb_evBoxOk 6 ⟨433, 441, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_256 :
    b4_10babb_evBoxOk 6 ⟨441, 449, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_257 :
    b4_10babb_evBoxOk 6 ⟨449, 457, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_258 :
    b4_10babb_evBoxOk 6 ⟨457, 465, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_259 :
    b4_10babb_evBoxOk 6 ⟨465, 473, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_260 :
    b4_10babb_evBoxOk 6 ⟨473, 481, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_261 :
    b4_10babb_evBoxOk 6 ⟨481, 489, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_262 :
    b4_10babb_evBoxOk 6 ⟨489, 497, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_263 :
    b4_10babb_evBoxOk 6 ⟨497, 505, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_264 :
    b4_10babb_evBoxOk 6 ⟨505, 521, 16, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_265 :
    b4_10babb_evBoxOk 6 ⟨521, 537, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_266 :
    b4_10babb_evBoxOk 6 ⟨537, 553, 16, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_267 :
    b4_10babb_evBoxOk 6 ⟨553, 569, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_268 :
    b4_10babb_evBoxOk 6 ⟨569, 585, 16, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_269 :
    b4_10babb_evBoxOk 6 ⟨585, 601, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_270 :
    b4_10babb_evBoxOk 6 ⟨601, 617, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_271 :
    b4_10babb_evBoxOk 6 ⟨617, 633, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_272 :
    b4_10babb_evBoxOk 6 ⟨633, 649, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_273 :
    b4_10babb_evBoxOk 6 ⟨649, 665, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_274 :
    b4_10babb_evBoxOk 6 ⟨665, 681, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_275 :
    b4_10babb_evBoxOk 6 ⟨681, 697, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_276 :
    b4_10babb_evBoxOk 6 ⟨697, 713, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_277 :
    b4_10babb_evBoxOk 6 ⟨713, 729, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_278 :
    b4_10babb_evBoxOk 6 ⟨729, 745, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_279 :
    b4_10babb_evBoxOk 6 ⟨745, 768, 16, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_10babb_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      1187 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      7 1 (b4_10babb_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_59 <|
  hr
private theorem b4_10babb_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      643 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      1187 128 (b4_10babb_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_119 <|
  hr
private theorem b4_10babb_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      199 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      643 64 (b4_10babb_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_179 <|
  hr
private theorem b4_10babb_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      329 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      199 16 (b4_10babb_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_239 <|
  hr
private theorem b4_10babb_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      329 16 b4_10babb_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_10babb_ev6_279 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_10babb_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babb_m11 b4_10babb_m12 b4_10babb_m22
      b4_10babb_m11Col b4_10babb_m12Col b4_10babb_m22Col
      b4_10babb_hsI b4_10babb_hσI b4_10babb_heI
      6 48 1
      7 1 b4_10babb_ev6_boxes = true :=
  b4_10babb_ev6_ok_s0 <|
  b4_10babb_ev6_ok_s1 <|
  b4_10babb_ev6_ok_s2 <|
  b4_10babb_ev6_ok_s3 <|
  b4_10babb_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
