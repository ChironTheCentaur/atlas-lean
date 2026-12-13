/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DSeamS200Core

/-!
# Mixed Even Chunk 3 for `[0.5145,0.515]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `sms2_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem sms2_00_ev6_0 :
    sms2_00_evBoxOk 6 ⟨896, 897, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_1 :
    sms2_00_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_2 :
    sms2_00_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_3 :
    sms2_00_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_4 :
    sms2_00_evBoxOk 6 ⟨903, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_5 :
    sms2_00_evBoxOk 6 ⟨907, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_6 :
    sms2_00_evBoxOk 6 ⟨911, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_7 :
    sms2_00_evBoxOk 6 ⟨915, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_8 :
    sms2_00_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_9 :
    sms2_00_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_10 :
    sms2_00_evBoxOk 6 ⟨927, 931, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_11 :
    sms2_00_evBoxOk 6 ⟨931, 935, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_12 :
    sms2_00_evBoxOk 6 ⟨935, 939, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_13 :
    sms2_00_evBoxOk 6 ⟨939, 943, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_14 :
    sms2_00_evBoxOk 6 ⟨943, 947, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_15 :
    sms2_00_evBoxOk 6 ⟨947, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_16 :
    sms2_00_evBoxOk 6 ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_17 :
    sms2_00_evBoxOk 6 ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_18 :
    sms2_00_evBoxOk 6 ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_19 :
    sms2_00_evBoxOk 6 ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_20 :
    sms2_00_evBoxOk 6 ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_21 :
    sms2_00_evBoxOk 6 ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_22 :
    sms2_00_evBoxOk 6 ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_23 :
    sms2_00_evBoxOk 6 ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_24 :
    sms2_00_evBoxOk 6 ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_25 :
    sms2_00_evBoxOk 6 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_26 :
    sms2_00_evBoxOk 6 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_27 :
    sms2_00_evBoxOk 6 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_28 :
    sms2_00_evBoxOk 6 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_29 :
    sms2_00_evBoxOk 6 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_30 :
    sms2_00_evBoxOk 6 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_31 :
    sms2_00_evBoxOk 6 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_32 :
    sms2_00_evBoxOk 6 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_33 :
    sms2_00_evBoxOk 6 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_34 :
    sms2_00_evBoxOk 6 ⟨1023, 1027, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_35 :
    sms2_00_evBoxOk 6 ⟨1027, 1031, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_36 :
    sms2_00_evBoxOk 6 ⟨1031, 1035, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_37 :
    sms2_00_evBoxOk 6 ⟨1035, 1039, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_38 :
    sms2_00_evBoxOk 6 ⟨1039, 1043, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_39 :
    sms2_00_evBoxOk 6 ⟨1043, 1047, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_40 :
    sms2_00_evBoxOk 6 ⟨1047, 1051, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_41 :
    sms2_00_evBoxOk 6 ⟨1051, 1055, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_42 :
    sms2_00_evBoxOk 6 ⟨1055, 1059, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_43 :
    sms2_00_evBoxOk 6 ⟨1059, 1063, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_44 :
    sms2_00_evBoxOk 6 ⟨1063, 1067, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_45 :
    sms2_00_evBoxOk 6 ⟨1067, 1071, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_46 :
    sms2_00_evBoxOk 6 ⟨1071, 1075, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_47 :
    sms2_00_evBoxOk 6 ⟨1075, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_48 :
    sms2_00_evBoxOk 6 ⟨1083, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_49 :
    sms2_00_evBoxOk 6 ⟨1091, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_50 :
    sms2_00_evBoxOk 6 ⟨1099, 1103, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_51 :
    sms2_00_evBoxOk 6 ⟨1103, 1107, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_52 :
    sms2_00_evBoxOk 6 ⟨1107, 1111, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_53 :
    sms2_00_evBoxOk 6 ⟨1111, 1115, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_54 :
    sms2_00_evBoxOk 6 ⟨1115, 1119, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_55 :
    sms2_00_evBoxOk 6 ⟨1119, 1123, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_56 :
    sms2_00_evBoxOk 6 ⟨1123, 1127, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_57 :
    sms2_00_evBoxOk 6 ⟨1127, 1131, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_58 :
    sms2_00_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_59 :
    sms2_00_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_60 :
    sms2_00_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_61 :
    sms2_00_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_62 :
    sms2_00_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_63 :
    sms2_00_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_64 :
    sms2_00_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_65 :
    sms2_00_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_66 :
    sms2_00_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_67 :
    sms2_00_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_68 :
    sms2_00_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_69 :
    sms2_00_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_70 :
    sms2_00_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_71 :
    sms2_00_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_72 :
    sms2_00_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_73 :
    sms2_00_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_74 :
    sms2_00_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_75 :
    sms2_00_evBoxOk 6 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_76 :
    sms2_00_evBoxOk 6 ⟨1203, 1207, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_77 :
    sms2_00_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_78 :
    sms2_00_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_79 :
    sms2_00_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_80 :
    sms2_00_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_81 :
    sms2_00_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_82 :
    sms2_00_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_83 :
    sms2_00_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_84 :
    sms2_00_evBoxOk 6 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_85 :
    sms2_00_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_86 :
    sms2_00_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_87 :
    sms2_00_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_88 :
    sms2_00_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_89 :
    sms2_00_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_90 :
    sms2_00_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_91 :
    sms2_00_evBoxOk 6 ⟨1235, 1237, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_92 :
    sms2_00_evBoxOk 6 ⟨1237, 1239, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_93 :
    sms2_00_evBoxOk 6 ⟨1239, 1240, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_94 :
    sms2_00_evBoxOk 6 ⟨1240, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_95 :
    sms2_00_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_96 :
    sms2_00_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_97 :
    sms2_00_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_98 :
    sms2_00_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_99 :
    sms2_00_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_100 :
    sms2_00_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_101 :
    sms2_00_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_102 :
    sms2_00_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_103 :
    sms2_00_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_104 :
    sms2_00_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_105 :
    sms2_00_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_106 :
    sms2_00_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_107 :
    sms2_00_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_108 :
    sms2_00_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_109 :
    sms2_00_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_110 :
    sms2_00_evBoxOk 6 ⟨1256, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_111 :
    sms2_00_evBoxOk 6 ⟨1257, 1258, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_112 :
    sms2_00_evBoxOk 6 ⟨629, 630, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_113 :
    sms2_00_evBoxOk 6 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_114 :
    sms2_00_evBoxOk 6 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_115 :
    sms2_00_evBoxOk 6 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_116 :
    sms2_00_evBoxOk 6 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_117 :
    sms2_00_evBoxOk 6 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_118 :
    sms2_00_evBoxOk 6 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_119 :
    sms2_00_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_120 :
    sms2_00_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_121 :
    sms2_00_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_122 :
    sms2_00_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_123 :
    sms2_00_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_124 :
    sms2_00_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_125 :
    sms2_00_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_126 :
    sms2_00_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_127 :
    sms2_00_evBoxOk 6 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_128 :
    sms2_00_evBoxOk 6 ⟨645, 647, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_129 :
    sms2_00_evBoxOk 6 ⟨647, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_130 :
    sms2_00_evBoxOk 6 ⟨649, 651, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_131 :
    sms2_00_evBoxOk 6 ⟨651, 653, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_132 :
    sms2_00_evBoxOk 6 ⟨653, 655, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_133 :
    sms2_00_evBoxOk 6 ⟨655, 657, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_134 :
    sms2_00_evBoxOk 6 ⟨657, 659, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_135 :
    sms2_00_evBoxOk 6 ⟨659, 661, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_136 :
    sms2_00_evBoxOk 6 ⟨661, 663, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_137 :
    sms2_00_evBoxOk 6 ⟨663, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_138 :
    sms2_00_evBoxOk 6 ⟨665, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_139 :
    sms2_00_evBoxOk 6 ⟨667, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_140 :
    sms2_00_evBoxOk 6 ⟨669, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_141 :
    sms2_00_evBoxOk 6 ⟨671, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_142 :
    sms2_00_evBoxOk 6 ⟨673, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_143 :
    sms2_00_evBoxOk 6 ⟨675, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_144 :
    sms2_00_evBoxOk 6 ⟨677, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_145 :
    sms2_00_evBoxOk 6 ⟨679, 681, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_146 :
    sms2_00_evBoxOk 6 ⟨681, 683, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_147 :
    sms2_00_evBoxOk 6 ⟨683, 685, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_148 :
    sms2_00_evBoxOk 6 ⟨685, 687, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_149 :
    sms2_00_evBoxOk 6 ⟨687, 689, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_150 :
    sms2_00_evBoxOk 6 ⟨689, 691, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_151 :
    sms2_00_evBoxOk 6 ⟨691, 695, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_152 :
    sms2_00_evBoxOk 6 ⟨695, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_153 :
    sms2_00_evBoxOk 6 ⟨699, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_154 :
    sms2_00_evBoxOk 6 ⟨703, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_155 :
    sms2_00_evBoxOk 6 ⟨707, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_156 :
    sms2_00_evBoxOk 6 ⟨711, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_157 :
    sms2_00_evBoxOk 6 ⟨715, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_158 :
    sms2_00_evBoxOk 6 ⟨719, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_159 :
    sms2_00_evBoxOk 6 ⟨723, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_160 :
    sms2_00_evBoxOk 6 ⟨727, 731, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_161 :
    sms2_00_evBoxOk 6 ⟨731, 735, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_162 :
    sms2_00_evBoxOk 6 ⟨735, 739, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_163 :
    sms2_00_evBoxOk 6 ⟨739, 743, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_164 :
    sms2_00_evBoxOk 6 ⟨743, 747, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_165 :
    sms2_00_evBoxOk 6 ⟨747, 751, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_166 :
    sms2_00_evBoxOk 6 ⟨751, 755, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_167 :
    sms2_00_evBoxOk 6 ⟨755, 759, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_168 :
    sms2_00_evBoxOk 6 ⟨759, 763, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_169 :
    sms2_00_evBoxOk 6 ⟨763, 767, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_170 :
    sms2_00_evBoxOk 6 ⟨767, 771, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_171 :
    sms2_00_evBoxOk 6 ⟨771, 775, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_172 :
    sms2_00_evBoxOk 6 ⟨775, 779, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_173 :
    sms2_00_evBoxOk 6 ⟨779, 783, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_174 :
    sms2_00_evBoxOk 6 ⟨783, 787, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_175 :
    sms2_00_evBoxOk 6 ⟨787, 791, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_176 :
    sms2_00_evBoxOk 6 ⟨791, 795, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_177 :
    sms2_00_evBoxOk 6 ⟨795, 799, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_178 :
    sms2_00_evBoxOk 6 ⟨799, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_179 :
    sms2_00_evBoxOk 6 ⟨803, 807, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_180 :
    sms2_00_evBoxOk 6 ⟨807, 811, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_181 :
    sms2_00_evBoxOk 6 ⟨811, 815, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_182 :
    sms2_00_evBoxOk 6 ⟨815, 819, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_183 :
    sms2_00_evBoxOk 6 ⟨819, 823, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_184 :
    sms2_00_evBoxOk 6 ⟨823, 827, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_185 :
    sms2_00_evBoxOk 6 ⟨827, 831, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_186 :
    sms2_00_evBoxOk 6 ⟨831, 835, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_187 :
    sms2_00_evBoxOk 6 ⟨835, 839, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_188 :
    sms2_00_evBoxOk 6 ⟨839, 843, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_189 :
    sms2_00_evBoxOk 6 ⟨843, 847, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_190 :
    sms2_00_evBoxOk 6 ⟨847, 851, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_191 :
    sms2_00_evBoxOk 6 ⟨851, 859, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_192 :
    sms2_00_evBoxOk 6 ⟨859, 867, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_193 :
    sms2_00_evBoxOk 6 ⟨867, 875, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_194 :
    sms2_00_evBoxOk 6 ⟨875, 883, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_195 :
    sms2_00_evBoxOk 6 ⟨883, 891, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_196 :
    sms2_00_evBoxOk 6 ⟨891, 899, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_197 :
    sms2_00_evBoxOk 6 ⟨899, 907, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_198 :
    sms2_00_evBoxOk 6 ⟨907, 915, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_199 :
    sms2_00_evBoxOk 6 ⟨915, 923, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_200 :
    sms2_00_evBoxOk 6 ⟨923, 931, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_201 :
    sms2_00_evBoxOk 6 ⟨931, 939, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_202 :
    sms2_00_evBoxOk 6 ⟨939, 947, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_203 :
    sms2_00_evBoxOk 6 ⟨947, 955, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_204 :
    sms2_00_evBoxOk 6 ⟨955, 963, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_205 :
    sms2_00_evBoxOk 6 ⟨963, 971, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_206 :
    sms2_00_evBoxOk 6 ⟨971, 979, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_207 :
    sms2_00_evBoxOk 6 ⟨979, 987, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_208 :
    sms2_00_evBoxOk 6 ⟨987, 995, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_209 :
    sms2_00_evBoxOk 6 ⟨995, 1003, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_210 :
    sms2_00_evBoxOk 6 ⟨1003, 1011, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_211 :
    sms2_00_evBoxOk 6 ⟨1011, 1019, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_212 :
    sms2_00_evBoxOk 6 ⟨1019, 1027, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_213 :
    sms2_00_evBoxOk 6 ⟨1027, 1035, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_214 :
    sms2_00_evBoxOk 6 ⟨1035, 1043, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_215 :
    sms2_00_evBoxOk 6 ⟨1043, 1051, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_216 :
    sms2_00_evBoxOk 6 ⟨1051, 1059, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_217 :
    sms2_00_evBoxOk 6 ⟨1059, 1075, 64, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_218 :
    sms2_00_evBoxOk 6 ⟨1075, 1091, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_219 :
    sms2_00_evBoxOk 6 ⟨1091, 1107, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_220 :
    sms2_00_evBoxOk 6 ⟨1107, 1123, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_221 :
    sms2_00_evBoxOk 6 ⟨1123, 1139, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_222 :
    sms2_00_evBoxOk 6 ⟨1139, 1155, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_223 :
    sms2_00_evBoxOk 6 ⟨1155, 1171, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_224 :
    sms2_00_evBoxOk 6 ⟨1171, 1187, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_225 :
    sms2_00_evBoxOk 6 ⟨1187, 1203, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_226 :
    sms2_00_evBoxOk 6 ⟨1203, 1219, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_227 :
    sms2_00_evBoxOk 6 ⟨1219, 1235, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_228 :
    sms2_00_evBoxOk 6 ⟨1235, 1251, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_229 :
    sms2_00_evBoxOk 6 ⟨1251, 1267, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_230 :
    sms2_00_evBoxOk 6 ⟨1267, 1283, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_231 :
    sms2_00_evBoxOk 6 ⟨1283, 1299, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_232 :
    sms2_00_evBoxOk 6 ⟨1299, 1315, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_233 :
    sms2_00_evBoxOk 6 ⟨1315, 1331, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_234 :
    sms2_00_evBoxOk 6 ⟨1331, 1347, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_235 :
    sms2_00_evBoxOk 6 ⟨1347, 1363, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_236 :
    sms2_00_evBoxOk 6 ⟨1363, 1379, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_237 :
    sms2_00_evBoxOk 6 ⟨1379, 1411, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_238 :
    sms2_00_evBoxOk 6 ⟨1411, 1443, 64, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_239 :
    sms2_00_evBoxOk 6 ⟨1443, 1475, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_240 :
    sms2_00_evBoxOk 6 ⟨1475, 1507, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_241 :
    sms2_00_evBoxOk 6 ⟨1507, 1539, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_242 :
    sms2_00_evBoxOk 6 ⟨1539, 1571, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_243 :
    sms2_00_evBoxOk 6 ⟨1571, 1603, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_244 :
    sms2_00_evBoxOk 6 ⟨1603, 1635, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_245 :
    sms2_00_evBoxOk 6 ⟨1635, 1667, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_246 :
    sms2_00_evBoxOk 6 ⟨1667, 1699, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_247 :
    sms2_00_evBoxOk 6 ⟨1699, 1731, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_248 :
    sms2_00_evBoxOk 6 ⟨1731, 1763, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_249 :
    sms2_00_evBoxOk 6 ⟨1763, 1795, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_250 :
    sms2_00_evBoxOk 6 ⟨1795, 1827, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_251 :
    sms2_00_evBoxOk 6 ⟨1827, 1859, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_252 :
    sms2_00_evBoxOk 6 ⟨1859, 1891, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_253 :
    sms2_00_evBoxOk 6 ⟨1891, 1923, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_254 :
    sms2_00_evBoxOk 6 ⟨1923, 1955, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_255 :
    sms2_00_evBoxOk 6 ⟨1955, 1987, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_256 :
    sms2_00_evBoxOk 6 ⟨1987, 2051, 64, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_257 :
    sms2_00_evBoxOk 6 ⟨2051, 2115, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_258 :
    sms2_00_evBoxOk 6 ⟨2115, 2179, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_259 :
    sms2_00_evBoxOk 6 ⟨2179, 2243, 64, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_260 :
    sms2_00_evBoxOk 6 ⟨2243, 2307, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_261 :
    sms2_00_evBoxOk 6 ⟨2307, 2371, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_262 :
    sms2_00_evBoxOk 6 ⟨2371, 2435, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_263 :
    sms2_00_evBoxOk 6 ⟨2435, 2499, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_264 :
    sms2_00_evBoxOk 6 ⟨2499, 2563, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_265 :
    sms2_00_evBoxOk 6 ⟨2563, 2627, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_266 :
    sms2_00_evBoxOk 6 ⟨2627, 2691, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_267 :
    sms2_00_evBoxOk 6 ⟨2691, 2755, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_268 :
    sms2_00_evBoxOk 6 ⟨2755, 2819, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_269 :
    sms2_00_evBoxOk 6 ⟨2819, 2883, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_270 :
    sms2_00_evBoxOk 6 ⟨2883, 2947, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_271 :
    sms2_00_evBoxOk 6 ⟨5894, 6019, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_272 :
    sms2_00_evBoxOk 6 ⟨6019, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem sms2_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      1139 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      7 1 (sms2_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_59 <|
  hr
private theorem sms2_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      637 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      1139 128 (sms2_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_119 <|
  hr
private theorem sms2_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      807 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      637 64 (sms2_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_179 <|
  hr
private theorem sms2_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      1475 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      807 64 (sms2_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_239 <|
  hr
private theorem sms2_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      1475 64 sms2_00_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) sms2_00_ev6_272 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem sms2_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      sms2_00_m11 sms2_00_m12 sms2_00_m22
      sms2_00_m11Col sms2_00_m12Col sms2_00_m22Col
      sms2_00_hsI sms2_00_hσI sms2_00_heI
      6 48 1
      7 1 sms2_00_ev6_boxes = true :=
  sms2_00_ev6_ok_s0 <|
  sms2_00_ev6_ok_s1 <|
  sms2_00_ev6_ok_s2 <|
  sms2_00_ev6_ok_s3 <|
  sms2_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
