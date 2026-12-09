/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Core

/-!
# Mixed Even Chunk 3 for `[0.517,0.5177]x[1.380667,1.382083]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b5a_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a_04_ev6_0 :
    b5a_04_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_1 :
    b5a_04_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_2 :
    b5a_04_evBoxOk 6 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_3 :
    b5a_04_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_4 :
    b5a_04_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_5 :
    b5a_04_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_6 :
    b5a_04_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_7 :
    b5a_04_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_8 :
    b5a_04_evBoxOk 6 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_9 :
    b5a_04_evBoxOk 6 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_10 :
    b5a_04_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_11 :
    b5a_04_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_12 :
    b5a_04_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_13 :
    b5a_04_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_14 :
    b5a_04_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_15 :
    b5a_04_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_16 :
    b5a_04_evBoxOk 6 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_17 :
    b5a_04_evBoxOk 6 ⟨947, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_18 :
    b5a_04_evBoxOk 6 ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_19 :
    b5a_04_evBoxOk 6 ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_20 :
    b5a_04_evBoxOk 6 ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_21 :
    b5a_04_evBoxOk 6 ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_22 :
    b5a_04_evBoxOk 6 ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_23 :
    b5a_04_evBoxOk 6 ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_24 :
    b5a_04_evBoxOk 6 ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_25 :
    b5a_04_evBoxOk 6 ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_26 :
    b5a_04_evBoxOk 6 ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_27 :
    b5a_04_evBoxOk 6 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_28 :
    b5a_04_evBoxOk 6 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_29 :
    b5a_04_evBoxOk 6 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_30 :
    b5a_04_evBoxOk 6 ⟨999, 1003, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_31 :
    b5a_04_evBoxOk 6 ⟨1003, 1007, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_32 :
    b5a_04_evBoxOk 6 ⟨1007, 1011, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_33 :
    b5a_04_evBoxOk 6 ⟨1011, 1015, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_34 :
    b5a_04_evBoxOk 6 ⟨1015, 1019, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_35 :
    b5a_04_evBoxOk 6 ⟨1019, 1023, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_36 :
    b5a_04_evBoxOk 6 ⟨1023, 1027, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_37 :
    b5a_04_evBoxOk 6 ⟨1027, 1031, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_38 :
    b5a_04_evBoxOk 6 ⟨1031, 1035, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_39 :
    b5a_04_evBoxOk 6 ⟨1035, 1039, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_40 :
    b5a_04_evBoxOk 6 ⟨1039, 1043, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_41 :
    b5a_04_evBoxOk 6 ⟨1043, 1047, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_42 :
    b5a_04_evBoxOk 6 ⟨1047, 1051, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_43 :
    b5a_04_evBoxOk 6 ⟨1051, 1055, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_44 :
    b5a_04_evBoxOk 6 ⟨1055, 1059, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_45 :
    b5a_04_evBoxOk 6 ⟨1059, 1063, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_46 :
    b5a_04_evBoxOk 6 ⟨1063, 1067, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_47 :
    b5a_04_evBoxOk 6 ⟨1067, 1071, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_48 :
    b5a_04_evBoxOk 6 ⟨1071, 1075, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_49 :
    b5a_04_evBoxOk 6 ⟨1075, 1079, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_50 :
    b5a_04_evBoxOk 6 ⟨1079, 1083, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_51 :
    b5a_04_evBoxOk 6 ⟨1083, 1087, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_52 :
    b5a_04_evBoxOk 6 ⟨1087, 1091, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_53 :
    b5a_04_evBoxOk 6 ⟨1091, 1095, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_54 :
    b5a_04_evBoxOk 6 ⟨1095, 1099, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_55 :
    b5a_04_evBoxOk 6 ⟨1099, 1103, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_56 :
    b5a_04_evBoxOk 6 ⟨1103, 1107, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_57 :
    b5a_04_evBoxOk 6 ⟨1107, 1111, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_58 :
    b5a_04_evBoxOk 6 ⟨1111, 1115, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_59 :
    b5a_04_evBoxOk 6 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_60 :
    b5a_04_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_61 :
    b5a_04_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_62 :
    b5a_04_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_63 :
    b5a_04_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_64 :
    b5a_04_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_65 :
    b5a_04_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_66 :
    b5a_04_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_67 :
    b5a_04_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_68 :
    b5a_04_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_69 :
    b5a_04_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_70 :
    b5a_04_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_71 :
    b5a_04_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_72 :
    b5a_04_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_73 :
    b5a_04_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_74 :
    b5a_04_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_75 :
    b5a_04_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_76 :
    b5a_04_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_77 :
    b5a_04_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_78 :
    b5a_04_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_79 :
    b5a_04_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_80 :
    b5a_04_evBoxOk 6 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_81 :
    b5a_04_evBoxOk 6 ⟨1203, 1207, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_82 :
    b5a_04_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_83 :
    b5a_04_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_84 :
    b5a_04_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_85 :
    b5a_04_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_86 :
    b5a_04_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_87 :
    b5a_04_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_88 :
    b5a_04_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_89 :
    b5a_04_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_90 :
    b5a_04_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_91 :
    b5a_04_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_92 :
    b5a_04_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_93 :
    b5a_04_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_94 :
    b5a_04_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_95 :
    b5a_04_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_96 :
    b5a_04_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_97 :
    b5a_04_evBoxOk 6 ⟨1237, 1239, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_98 :
    b5a_04_evBoxOk 6 ⟨1239, 1241, 128, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_99 :
    b5a_04_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_100 :
    b5a_04_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_101 :
    b5a_04_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_102 :
    b5a_04_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_103 :
    b5a_04_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_104 :
    b5a_04_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_105 :
    b5a_04_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_106 :
    b5a_04_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_107 :
    b5a_04_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_108 :
    b5a_04_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_109 :
    b5a_04_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_110 :
    b5a_04_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_111 :
    b5a_04_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_112 :
    b5a_04_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_113 :
    b5a_04_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_114 :
    b5a_04_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_115 :
    b5a_04_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_116 :
    b5a_04_evBoxOk 6 ⟨1258, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_117 :
    b5a_04_evBoxOk 6 ⟨1259, 1260, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_118 :
    b5a_04_evBoxOk 6 ⟨1260, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_119 :
    b5a_04_evBoxOk 6 ⟨1261, 1262, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_120 :
    b5a_04_evBoxOk 6 ⟨631, 632, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_121 :
    b5a_04_evBoxOk 6 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_122 :
    b5a_04_evBoxOk 6 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_123 :
    b5a_04_evBoxOk 6 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_124 :
    b5a_04_evBoxOk 6 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_125 :
    b5a_04_evBoxOk 6 ⟨636, 637, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_126 :
    b5a_04_evBoxOk 6 ⟨637, 638, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_127 :
    b5a_04_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_128 :
    b5a_04_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_129 :
    b5a_04_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_130 :
    b5a_04_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_131 :
    b5a_04_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_132 :
    b5a_04_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_133 :
    b5a_04_evBoxOk 6 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_134 :
    b5a_04_evBoxOk 6 ⟨645, 646, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_135 :
    b5a_04_evBoxOk 6 ⟨646, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_136 :
    b5a_04_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_137 :
    b5a_04_evBoxOk 6 ⟨648, 649, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_138 :
    b5a_04_evBoxOk 6 ⟨649, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_139 :
    b5a_04_evBoxOk 6 ⟨651, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_140 :
    b5a_04_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_141 :
    b5a_04_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_142 :
    b5a_04_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_143 :
    b5a_04_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_144 :
    b5a_04_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_145 :
    b5a_04_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_146 :
    b5a_04_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_147 :
    b5a_04_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_148 :
    b5a_04_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_149 :
    b5a_04_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_150 :
    b5a_04_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_151 :
    b5a_04_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_152 :
    b5a_04_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_153 :
    b5a_04_evBoxOk 6 ⟨679, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_154 :
    b5a_04_evBoxOk 6 ⟨681, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_155 :
    b5a_04_evBoxOk 6 ⟨683, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_156 :
    b5a_04_evBoxOk 6 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_157 :
    b5a_04_evBoxOk 6 ⟨687, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_158 :
    b5a_04_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_159 :
    b5a_04_evBoxOk 6 ⟨691, 693, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_160 :
    b5a_04_evBoxOk 6 ⟨693, 695, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_161 :
    b5a_04_evBoxOk 6 ⟨695, 697, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_162 :
    b5a_04_evBoxOk 6 ⟨697, 699, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_163 :
    b5a_04_evBoxOk 6 ⟨699, 703, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_164 :
    b5a_04_evBoxOk 6 ⟨703, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_165 :
    b5a_04_evBoxOk 6 ⟨707, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_166 :
    b5a_04_evBoxOk 6 ⟨711, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_167 :
    b5a_04_evBoxOk 6 ⟨715, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_168 :
    b5a_04_evBoxOk 6 ⟨719, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_169 :
    b5a_04_evBoxOk 6 ⟨723, 727, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_170 :
    b5a_04_evBoxOk 6 ⟨727, 731, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_171 :
    b5a_04_evBoxOk 6 ⟨731, 735, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_172 :
    b5a_04_evBoxOk 6 ⟨735, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_173 :
    b5a_04_evBoxOk 6 ⟨739, 743, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_174 :
    b5a_04_evBoxOk 6 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_175 :
    b5a_04_evBoxOk 6 ⟨747, 751, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_176 :
    b5a_04_evBoxOk 6 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_177 :
    b5a_04_evBoxOk 6 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_178 :
    b5a_04_evBoxOk 6 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_179 :
    b5a_04_evBoxOk 6 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_180 :
    b5a_04_evBoxOk 6 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_181 :
    b5a_04_evBoxOk 6 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_182 :
    b5a_04_evBoxOk 6 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_183 :
    b5a_04_evBoxOk 6 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_184 :
    b5a_04_evBoxOk 6 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_185 :
    b5a_04_evBoxOk 6 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_186 :
    b5a_04_evBoxOk 6 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_187 :
    b5a_04_evBoxOk 6 ⟨795, 799, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_188 :
    b5a_04_evBoxOk 6 ⟨799, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_189 :
    b5a_04_evBoxOk 6 ⟨803, 807, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_190 :
    b5a_04_evBoxOk 6 ⟨807, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_191 :
    b5a_04_evBoxOk 6 ⟨811, 815, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_192 :
    b5a_04_evBoxOk 6 ⟨815, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_193 :
    b5a_04_evBoxOk 6 ⟨819, 823, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_194 :
    b5a_04_evBoxOk 6 ⟨823, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_195 :
    b5a_04_evBoxOk 6 ⟨827, 831, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_196 :
    b5a_04_evBoxOk 6 ⟨831, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_197 :
    b5a_04_evBoxOk 6 ⟨835, 839, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_198 :
    b5a_04_evBoxOk 6 ⟨839, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_199 :
    b5a_04_evBoxOk 6 ⟨843, 847, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_200 :
    b5a_04_evBoxOk 6 ⟨847, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_201 :
    b5a_04_evBoxOk 6 ⟨851, 855, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_202 :
    b5a_04_evBoxOk 6 ⟨855, 859, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_203 :
    b5a_04_evBoxOk 6 ⟨859, 863, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_204 :
    b5a_04_evBoxOk 6 ⟨863, 867, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_205 :
    b5a_04_evBoxOk 6 ⟨867, 875, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_206 :
    b5a_04_evBoxOk 6 ⟨875, 883, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_207 :
    b5a_04_evBoxOk 6 ⟨883, 891, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_208 :
    b5a_04_evBoxOk 6 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_209 :
    b5a_04_evBoxOk 6 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_210 :
    b5a_04_evBoxOk 6 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_211 :
    b5a_04_evBoxOk 6 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_212 :
    b5a_04_evBoxOk 6 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_213 :
    b5a_04_evBoxOk 6 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_214 :
    b5a_04_evBoxOk 6 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_215 :
    b5a_04_evBoxOk 6 ⟨947, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_216 :
    b5a_04_evBoxOk 6 ⟨955, 963, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_217 :
    b5a_04_evBoxOk 6 ⟨963, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_218 :
    b5a_04_evBoxOk 6 ⟨971, 979, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_219 :
    b5a_04_evBoxOk 6 ⟨979, 987, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_220 :
    b5a_04_evBoxOk 6 ⟨987, 995, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_221 :
    b5a_04_evBoxOk 6 ⟨995, 1003, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_222 :
    b5a_04_evBoxOk 6 ⟨1003, 1011, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_223 :
    b5a_04_evBoxOk 6 ⟨1011, 1019, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_224 :
    b5a_04_evBoxOk 6 ⟨1019, 1027, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_225 :
    b5a_04_evBoxOk 6 ⟨1027, 1035, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_226 :
    b5a_04_evBoxOk 6 ⟨1035, 1043, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_227 :
    b5a_04_evBoxOk 6 ⟨1043, 1051, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_228 :
    b5a_04_evBoxOk 6 ⟨1051, 1059, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_229 :
    b5a_04_evBoxOk 6 ⟨1059, 1067, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_230 :
    b5a_04_evBoxOk 6 ⟨1067, 1075, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_231 :
    b5a_04_evBoxOk 6 ⟨1075, 1083, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_232 :
    b5a_04_evBoxOk 6 ⟨1083, 1099, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_233 :
    b5a_04_evBoxOk 6 ⟨1099, 1115, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_234 :
    b5a_04_evBoxOk 6 ⟨1115, 1131, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_235 :
    b5a_04_evBoxOk 6 ⟨1131, 1147, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_236 :
    b5a_04_evBoxOk 6 ⟨1147, 1163, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_237 :
    b5a_04_evBoxOk 6 ⟨1163, 1179, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_238 :
    b5a_04_evBoxOk 6 ⟨1179, 1195, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_239 :
    b5a_04_evBoxOk 6 ⟨1195, 1211, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_240 :
    b5a_04_evBoxOk 6 ⟨1211, 1227, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_241 :
    b5a_04_evBoxOk 6 ⟨1227, 1243, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_242 :
    b5a_04_evBoxOk 6 ⟨1243, 1259, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_243 :
    b5a_04_evBoxOk 6 ⟨1259, 1275, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_244 :
    b5a_04_evBoxOk 6 ⟨1275, 1291, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_245 :
    b5a_04_evBoxOk 6 ⟨1291, 1307, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_246 :
    b5a_04_evBoxOk 6 ⟨1307, 1323, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_247 :
    b5a_04_evBoxOk 6 ⟨1323, 1339, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_248 :
    b5a_04_evBoxOk 6 ⟨1339, 1355, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_249 :
    b5a_04_evBoxOk 6 ⟨1355, 1371, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_250 :
    b5a_04_evBoxOk 6 ⟨1371, 1387, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_251 :
    b5a_04_evBoxOk 6 ⟨1387, 1403, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_252 :
    b5a_04_evBoxOk 6 ⟨1403, 1419, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_253 :
    b5a_04_evBoxOk 6 ⟨1419, 1451, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_254 :
    b5a_04_evBoxOk 6 ⟨1451, 1483, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_255 :
    b5a_04_evBoxOk 6 ⟨1483, 1515, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_256 :
    b5a_04_evBoxOk 6 ⟨1515, 1547, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_257 :
    b5a_04_evBoxOk 6 ⟨1547, 1579, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_258 :
    b5a_04_evBoxOk 6 ⟨1579, 1611, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_259 :
    b5a_04_evBoxOk 6 ⟨1611, 1643, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_260 :
    b5a_04_evBoxOk 6 ⟨1643, 1675, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_261 :
    b5a_04_evBoxOk 6 ⟨1675, 1707, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_262 :
    b5a_04_evBoxOk 6 ⟨1707, 1739, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_263 :
    b5a_04_evBoxOk 6 ⟨1739, 1771, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_264 :
    b5a_04_evBoxOk 6 ⟨1771, 1803, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_265 :
    b5a_04_evBoxOk 6 ⟨1803, 1835, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_266 :
    b5a_04_evBoxOk 6 ⟨1835, 1867, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_267 :
    b5a_04_evBoxOk 6 ⟨1867, 1899, 64, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_268 :
    b5a_04_evBoxOk 6 ⟨1899, 1931, 64, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_269 :
    b5a_04_evBoxOk 6 ⟨1931, 1963, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_270 :
    b5a_04_evBoxOk 6 ⟨1963, 1995, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_271 :
    b5a_04_evBoxOk 6 ⟨1995, 2027, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_272 :
    b5a_04_evBoxOk 6 ⟨2027, 2059, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_273 :
    b5a_04_evBoxOk 6 ⟨2059, 2091, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_274 :
    b5a_04_evBoxOk 6 ⟨2091, 2155, 64, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_275 :
    b5a_04_evBoxOk 6 ⟨2155, 2219, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_276 :
    b5a_04_evBoxOk 6 ⟨2219, 2283, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_277 :
    b5a_04_evBoxOk 6 ⟨2283, 2347, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_278 :
    b5a_04_evBoxOk 6 ⟨2347, 2411, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_279 :
    b5a_04_evBoxOk 6 ⟨2411, 2475, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_280 :
    b5a_04_evBoxOk 6 ⟨2475, 2539, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_281 :
    b5a_04_evBoxOk 6 ⟨2539, 2603, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_282 :
    b5a_04_evBoxOk 6 ⟨2603, 2667, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_283 :
    b5a_04_evBoxOk 6 ⟨2667, 2731, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_284 :
    b5a_04_evBoxOk 6 ⟨2731, 2795, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_285 :
    b5a_04_evBoxOk 6 ⟨2795, 2859, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_286 :
    b5a_04_evBoxOk 6 ⟨2859, 2923, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_287 :
    b5a_04_evBoxOk 6 ⟨2923, 2987, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_288 :
    b5a_04_evBoxOk 6 ⟨2987, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      1119 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      7 1 (b5a_04_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_59 <|
  hr
private theorem b5a_04_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      1262 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      1119 128 (b5a_04_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_119 <|
  hr
private theorem b5a_04_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      767 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      1262 128 (b5a_04_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_179 <|
  hr
private theorem b5a_04_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      1211 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      767 64 (b5a_04_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_239 <|
  hr
private theorem b5a_04_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      1211 64 b5a_04_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev6_288 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5a_04_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      6 48 1
      7 1 b5a_04_ev6_boxes = true :=
  b5a_04_ev6_ok_s0 <|
  b5a_04_ev6_ok_s1 <|
  b5a_04_ev6_ok_s2 <|
  b5a_04_ev6_ok_s3 <|
  b5a_04_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
