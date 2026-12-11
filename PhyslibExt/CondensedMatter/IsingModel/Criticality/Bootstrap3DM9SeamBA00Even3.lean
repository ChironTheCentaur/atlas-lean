/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM9SeamBA00Core

/-!
# Mixed Even Chunk 3 for `[0.515,0.516]x[1.370937,1.371719]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9sba_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9sba_00_ev6_0 :
    m9sba_00_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_1 :
    m9sba_00_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_2 :
    m9sba_00_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_3 :
    m9sba_00_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_4 :
    m9sba_00_evBoxOk 6 ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_5 :
    m9sba_00_evBoxOk 6 ⟨907, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_6 :
    m9sba_00_evBoxOk 6 ⟨911, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_7 :
    m9sba_00_evBoxOk 6 ⟨915, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_8 :
    m9sba_00_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_9 :
    m9sba_00_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_10 :
    m9sba_00_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_11 :
    m9sba_00_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_12 :
    m9sba_00_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_13 :
    m9sba_00_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_14 :
    m9sba_00_evBoxOk 6 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_15 :
    m9sba_00_evBoxOk 6 ⟨947, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_16 :
    m9sba_00_evBoxOk 6 ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_17 :
    m9sba_00_evBoxOk 6 ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_18 :
    m9sba_00_evBoxOk 6 ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_19 :
    m9sba_00_evBoxOk 6 ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_20 :
    m9sba_00_evBoxOk 6 ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_21 :
    m9sba_00_evBoxOk 6 ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_22 :
    m9sba_00_evBoxOk 6 ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_23 :
    m9sba_00_evBoxOk 6 ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_24 :
    m9sba_00_evBoxOk 6 ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_25 :
    m9sba_00_evBoxOk 6 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_26 :
    m9sba_00_evBoxOk 6 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_27 :
    m9sba_00_evBoxOk 6 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_28 :
    m9sba_00_evBoxOk 6 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_29 :
    m9sba_00_evBoxOk 6 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_30 :
    m9sba_00_evBoxOk 6 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_31 :
    m9sba_00_evBoxOk 6 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_32 :
    m9sba_00_evBoxOk 6 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_33 :
    m9sba_00_evBoxOk 6 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_34 :
    m9sba_00_evBoxOk 6 ⟨1023, 1027, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_35 :
    m9sba_00_evBoxOk 6 ⟨1027, 1031, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_36 :
    m9sba_00_evBoxOk 6 ⟨1031, 1035, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_37 :
    m9sba_00_evBoxOk 6 ⟨1035, 1039, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_38 :
    m9sba_00_evBoxOk 6 ⟨1039, 1043, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_39 :
    m9sba_00_evBoxOk 6 ⟨1043, 1047, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_40 :
    m9sba_00_evBoxOk 6 ⟨1047, 1051, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_41 :
    m9sba_00_evBoxOk 6 ⟨1051, 1055, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_42 :
    m9sba_00_evBoxOk 6 ⟨1055, 1059, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_43 :
    m9sba_00_evBoxOk 6 ⟨1059, 1063, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_44 :
    m9sba_00_evBoxOk 6 ⟨1063, 1067, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_45 :
    m9sba_00_evBoxOk 6 ⟨1067, 1071, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_46 :
    m9sba_00_evBoxOk 6 ⟨1071, 1075, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_47 :
    m9sba_00_evBoxOk 6 ⟨1075, 1079, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_48 :
    m9sba_00_evBoxOk 6 ⟨1079, 1083, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_49 :
    m9sba_00_evBoxOk 6 ⟨1083, 1087, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_50 :
    m9sba_00_evBoxOk 6 ⟨1087, 1091, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_51 :
    m9sba_00_evBoxOk 6 ⟨1091, 1095, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_52 :
    m9sba_00_evBoxOk 6 ⟨1095, 1099, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_53 :
    m9sba_00_evBoxOk 6 ⟨1099, 1103, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_54 :
    m9sba_00_evBoxOk 6 ⟨1103, 1107, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_55 :
    m9sba_00_evBoxOk 6 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_56 :
    m9sba_00_evBoxOk 6 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_57 :
    m9sba_00_evBoxOk 6 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_58 :
    m9sba_00_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_59 :
    m9sba_00_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_60 :
    m9sba_00_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_61 :
    m9sba_00_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_62 :
    m9sba_00_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_63 :
    m9sba_00_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_64 :
    m9sba_00_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_65 :
    m9sba_00_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_66 :
    m9sba_00_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_67 :
    m9sba_00_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_68 :
    m9sba_00_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_69 :
    m9sba_00_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_70 :
    m9sba_00_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_71 :
    m9sba_00_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_72 :
    m9sba_00_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_73 :
    m9sba_00_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_74 :
    m9sba_00_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_75 :
    m9sba_00_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_76 :
    m9sba_00_evBoxOk 6 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_77 :
    m9sba_00_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_78 :
    m9sba_00_evBoxOk 6 ⟨1199, 1203, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_79 :
    m9sba_00_evBoxOk 6 ⟨1203, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_80 :
    m9sba_00_evBoxOk 6 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_81 :
    m9sba_00_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_82 :
    m9sba_00_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_83 :
    m9sba_00_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_84 :
    m9sba_00_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_85 :
    m9sba_00_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_86 :
    m9sba_00_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_87 :
    m9sba_00_evBoxOk 6 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_88 :
    m9sba_00_evBoxOk 6 ⟨1221, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_89 :
    m9sba_00_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_90 :
    m9sba_00_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_91 :
    m9sba_00_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_92 :
    m9sba_00_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_93 :
    m9sba_00_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_94 :
    m9sba_00_evBoxOk 6 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_95 :
    m9sba_00_evBoxOk 6 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_96 :
    m9sba_00_evBoxOk 6 ⟨1237, 1239, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_97 :
    m9sba_00_evBoxOk 6 ⟨1239, 1241, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_98 :
    m9sba_00_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_99 :
    m9sba_00_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_100 :
    m9sba_00_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_101 :
    m9sba_00_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_102 :
    m9sba_00_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_103 :
    m9sba_00_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_104 :
    m9sba_00_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_105 :
    m9sba_00_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_106 :
    m9sba_00_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_107 :
    m9sba_00_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_108 :
    m9sba_00_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_109 :
    m9sba_00_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_110 :
    m9sba_00_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_111 :
    m9sba_00_evBoxOk 6 ⟨1254, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_112 :
    m9sba_00_evBoxOk 6 ⟨1255, 1256, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_113 :
    m9sba_00_evBoxOk 6 ⟨628, 629, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_114 :
    m9sba_00_evBoxOk 6 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_115 :
    m9sba_00_evBoxOk 6 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_116 :
    m9sba_00_evBoxOk 6 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_117 :
    m9sba_00_evBoxOk 6 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_118 :
    m9sba_00_evBoxOk 6 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_119 :
    m9sba_00_evBoxOk 6 ⟨634, 635, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_120 :
    m9sba_00_evBoxOk 6 ⟨635, 636, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_121 :
    m9sba_00_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_122 :
    m9sba_00_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_123 :
    m9sba_00_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_124 :
    m9sba_00_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_125 :
    m9sba_00_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_126 :
    m9sba_00_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_127 :
    m9sba_00_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_128 :
    m9sba_00_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_129 :
    m9sba_00_evBoxOk 6 ⟨644, 645, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_130 :
    m9sba_00_evBoxOk 6 ⟨645, 646, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_131 :
    m9sba_00_evBoxOk 6 ⟨646, 647, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_132 :
    m9sba_00_evBoxOk 6 ⟨647, 648, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_133 :
    m9sba_00_evBoxOk 6 ⟨324, 325, 32, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_134 :
    m9sba_00_evBoxOk 6 ⟨325, 326, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_135 :
    m9sba_00_evBoxOk 6 ⟨326, 327, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_136 :
    m9sba_00_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_137 :
    m9sba_00_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_138 :
    m9sba_00_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_139 :
    m9sba_00_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_140 :
    m9sba_00_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_141 :
    m9sba_00_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_142 :
    m9sba_00_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_143 :
    m9sba_00_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_144 :
    m9sba_00_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_145 :
    m9sba_00_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_146 :
    m9sba_00_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_147 :
    m9sba_00_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_148 :
    m9sba_00_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_149 :
    m9sba_00_evBoxOk 6 ⟨340, 341, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_150 :
    m9sba_00_evBoxOk 6 ⟨341, 342, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_151 :
    m9sba_00_evBoxOk 6 ⟨342, 343, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_152 :
    m9sba_00_evBoxOk 6 ⟨343, 344, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_153 :
    m9sba_00_evBoxOk 6 ⟨344, 345, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_154 :
    m9sba_00_evBoxOk 6 ⟨345, 346, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_155 :
    m9sba_00_evBoxOk 6 ⟨346, 347, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_156 :
    m9sba_00_evBoxOk 6 ⟨347, 348, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_157 :
    m9sba_00_evBoxOk 6 ⟨348, 349, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_158 :
    m9sba_00_evBoxOk 6 ⟨349, 350, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_159 :
    m9sba_00_evBoxOk 6 ⟨175, 176, 16, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_160 :
    m9sba_00_evBoxOk 6 ⟨176, 177, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_161 :
    m9sba_00_evBoxOk 6 ⟨177, 178, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_162 :
    m9sba_00_evBoxOk 6 ⟨178, 179, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_163 :
    m9sba_00_evBoxOk 6 ⟨179, 180, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_164 :
    m9sba_00_evBoxOk 6 ⟨180, 181, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_165 :
    m9sba_00_evBoxOk 6 ⟨181, 182, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_166 :
    m9sba_00_evBoxOk 6 ⟨182, 183, 16, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_167 :
    m9sba_00_evBoxOk 6 ⟨183, 184, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_168 :
    m9sba_00_evBoxOk 6 ⟨184, 185, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_169 :
    m9sba_00_evBoxOk 6 ⟨185, 186, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_170 :
    m9sba_00_evBoxOk 6 ⟨186, 187, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_171 :
    m9sba_00_evBoxOk 6 ⟨187, 188, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_172 :
    m9sba_00_evBoxOk 6 ⟨188, 189, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_173 :
    m9sba_00_evBoxOk 6 ⟨189, 190, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_174 :
    m9sba_00_evBoxOk 6 ⟨190, 191, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_175 :
    m9sba_00_evBoxOk 6 ⟨191, 192, 16, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_176 :
    m9sba_00_evBoxOk 6 ⟨192, 193, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_177 :
    m9sba_00_evBoxOk 6 ⟨193, 194, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_178 :
    m9sba_00_evBoxOk 6 ⟨194, 195, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_179 :
    m9sba_00_evBoxOk 6 ⟨195, 196, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_180 :
    m9sba_00_evBoxOk 6 ⟨196, 197, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_181 :
    m9sba_00_evBoxOk 6 ⟨197, 198, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_182 :
    m9sba_00_evBoxOk 6 ⟨198, 199, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_183 :
    m9sba_00_evBoxOk 6 ⟨199, 200, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_184 :
    m9sba_00_evBoxOk 6 ⟨200, 201, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_185 :
    m9sba_00_evBoxOk 6 ⟨201, 202, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_186 :
    m9sba_00_evBoxOk 6 ⟨202, 203, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_187 :
    m9sba_00_evBoxOk 6 ⟨203, 204, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_188 :
    m9sba_00_evBoxOk 6 ⟨204, 205, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_189 :
    m9sba_00_evBoxOk 6 ⟨205, 206, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_190 :
    m9sba_00_evBoxOk 6 ⟨206, 207, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_191 :
    m9sba_00_evBoxOk 6 ⟨207, 208, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_192 :
    m9sba_00_evBoxOk 6 ⟨208, 209, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_193 :
    m9sba_00_evBoxOk 6 ⟨209, 210, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_194 :
    m9sba_00_evBoxOk 6 ⟨210, 211, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_195 :
    m9sba_00_evBoxOk 6 ⟨211, 213, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_196 :
    m9sba_00_evBoxOk 6 ⟨213, 215, 16, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_197 :
    m9sba_00_evBoxOk 6 ⟨215, 217, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_198 :
    m9sba_00_evBoxOk 6 ⟨217, 219, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_199 :
    m9sba_00_evBoxOk 6 ⟨219, 221, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_200 :
    m9sba_00_evBoxOk 6 ⟨221, 223, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_201 :
    m9sba_00_evBoxOk 6 ⟨223, 225, 16, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_202 :
    m9sba_00_evBoxOk 6 ⟨225, 227, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_203 :
    m9sba_00_evBoxOk 6 ⟨227, 229, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_204 :
    m9sba_00_evBoxOk 6 ⟨229, 231, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_205 :
    m9sba_00_evBoxOk 6 ⟨231, 233, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_206 :
    m9sba_00_evBoxOk 6 ⟨233, 235, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_207 :
    m9sba_00_evBoxOk 6 ⟨235, 237, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_208 :
    m9sba_00_evBoxOk 6 ⟨237, 239, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_209 :
    m9sba_00_evBoxOk 6 ⟨239, 241, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_210 :
    m9sba_00_evBoxOk 6 ⟨241, 243, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_211 :
    m9sba_00_evBoxOk 6 ⟨243, 245, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_212 :
    m9sba_00_evBoxOk 6 ⟨245, 247, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_213 :
    m9sba_00_evBoxOk 6 ⟨247, 249, 16, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_214 :
    m9sba_00_evBoxOk 6 ⟨249, 251, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_215 :
    m9sba_00_evBoxOk 6 ⟨251, 253, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_216 :
    m9sba_00_evBoxOk 6 ⟨253, 255, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_217 :
    m9sba_00_evBoxOk 6 ⟨255, 257, 16, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_218 :
    m9sba_00_evBoxOk 6 ⟨257, 259, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_219 :
    m9sba_00_evBoxOk 6 ⟨259, 261, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_220 :
    m9sba_00_evBoxOk 6 ⟨261, 263, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_221 :
    m9sba_00_evBoxOk 6 ⟨263, 265, 16, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_222 :
    m9sba_00_evBoxOk 6 ⟨265, 269, 16, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_223 :
    m9sba_00_evBoxOk 6 ⟨269, 273, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_224 :
    m9sba_00_evBoxOk 6 ⟨273, 277, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_225 :
    m9sba_00_evBoxOk 6 ⟨277, 281, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_226 :
    m9sba_00_evBoxOk 6 ⟨281, 285, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_227 :
    m9sba_00_evBoxOk 6 ⟨285, 289, 16, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_228 :
    m9sba_00_evBoxOk 6 ⟨289, 293, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_229 :
    m9sba_00_evBoxOk 6 ⟨293, 297, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_230 :
    m9sba_00_evBoxOk 6 ⟨297, 301, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_231 :
    m9sba_00_evBoxOk 6 ⟨301, 305, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_232 :
    m9sba_00_evBoxOk 6 ⟨305, 309, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_233 :
    m9sba_00_evBoxOk 6 ⟨309, 313, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_234 :
    m9sba_00_evBoxOk 6 ⟨313, 317, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_235 :
    m9sba_00_evBoxOk 6 ⟨317, 321, 16, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_236 :
    m9sba_00_evBoxOk 6 ⟨321, 325, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_237 :
    m9sba_00_evBoxOk 6 ⟨325, 329, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_238 :
    m9sba_00_evBoxOk 6 ⟨329, 333, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_239 :
    m9sba_00_evBoxOk 6 ⟨333, 337, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_240 :
    m9sba_00_evBoxOk 6 ⟨337, 341, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_241 :
    m9sba_00_evBoxOk 6 ⟨341, 345, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_242 :
    m9sba_00_evBoxOk 6 ⟨345, 349, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_243 :
    m9sba_00_evBoxOk 6 ⟨349, 353, 16, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_244 :
    m9sba_00_evBoxOk 6 ⟨353, 361, 16, 13, 5, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_245 :
    m9sba_00_evBoxOk 6 ⟨361, 369, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_246 :
    m9sba_00_evBoxOk 6 ⟨369, 377, 16, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_247 :
    m9sba_00_evBoxOk 6 ⟨377, 385, 16, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_248 :
    m9sba_00_evBoxOk 6 ⟨385, 393, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_249 :
    m9sba_00_evBoxOk 6 ⟨393, 401, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_250 :
    m9sba_00_evBoxOk 6 ⟨401, 409, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_251 :
    m9sba_00_evBoxOk 6 ⟨409, 417, 16, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_252 :
    m9sba_00_evBoxOk 6 ⟨417, 425, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_253 :
    m9sba_00_evBoxOk 6 ⟨425, 433, 16, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_254 :
    m9sba_00_evBoxOk 6 ⟨433, 441, 16, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_255 :
    m9sba_00_evBoxOk 6 ⟨441, 449, 16, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_256 :
    m9sba_00_evBoxOk 6 ⟨449, 457, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_257 :
    m9sba_00_evBoxOk 6 ⟨457, 465, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_258 :
    m9sba_00_evBoxOk 6 ⟨465, 473, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_259 :
    m9sba_00_evBoxOk 6 ⟨473, 481, 16, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_260 :
    m9sba_00_evBoxOk 6 ⟨481, 489, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_261 :
    m9sba_00_evBoxOk 6 ⟨489, 497, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_262 :
    m9sba_00_evBoxOk 6 ⟨497, 505, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_263 :
    m9sba_00_evBoxOk 6 ⟨505, 513, 16, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_264 :
    m9sba_00_evBoxOk 6 ⟨513, 521, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_265 :
    m9sba_00_evBoxOk 6 ⟨521, 529, 16, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_266 :
    m9sba_00_evBoxOk 6 ⟨529, 545, 16, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_267 :
    m9sba_00_evBoxOk 6 ⟨545, 561, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_268 :
    m9sba_00_evBoxOk 6 ⟨561, 577, 16, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_269 :
    m9sba_00_evBoxOk 6 ⟨577, 593, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_270 :
    m9sba_00_evBoxOk 6 ⟨593, 609, 16, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_271 :
    m9sba_00_evBoxOk 6 ⟨609, 625, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_272 :
    m9sba_00_evBoxOk 6 ⟨625, 641, 16, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_273 :
    m9sba_00_evBoxOk 6 ⟨641, 657, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_274 :
    m9sba_00_evBoxOk 6 ⟨657, 673, 16, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_275 :
    m9sba_00_evBoxOk 6 ⟨673, 689, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_276 :
    m9sba_00_evBoxOk 6 ⟨689, 705, 16, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_277 :
    m9sba_00_evBoxOk 6 ⟨705, 721, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_278 :
    m9sba_00_evBoxOk 6 ⟨721, 737, 16, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_279 :
    m9sba_00_evBoxOk 6 ⟨1474, 1505, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_280 :
    m9sba_00_evBoxOk 6 ⟨1505, 1536, 32, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9sba_00_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      1127 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      7 1 (m9sba_00_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_59 <|
  hr
private theorem m9sba_00_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      635 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      1127 128 (m9sba_00_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_119 <|
  hr
private theorem m9sba_00_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      196 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      635 64 (m9sba_00_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_179 <|
  hr
private theorem m9sba_00_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      337 16 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      196 16 (m9sba_00_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_239 <|
  hr
private theorem m9sba_00_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      337 16 m9sba_00_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9sba_00_ev6_280 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9sba_00_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9sba_00_m11 m9sba_00_m12 m9sba_00_m22
      m9sba_00_m11Col m9sba_00_m12Col m9sba_00_m22Col
      m9sba_00_hsI m9sba_00_hσI m9sba_00_heI
      6 48 1
      7 1 m9sba_00_ev6_boxes = true :=
  m9sba_00_ev6_ok_s0 <|
  m9sba_00_ev6_ok_s1 <|
  m9sba_00_ev6_ok_s2 <|
  m9sba_00_ev6_ok_s3 <|
  m9sba_00_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
