/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiB02bCore

/-!
# Mixed Even Chunk 3 for `[0.512,0.5135]x[1.378125,1.38]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m7bbhb_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhb_02b_ev6_0 :
    m7bbhb_02b_evBoxOk 6 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_1 :
    m7bbhb_02b_evBoxOk 6 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_2 :
    m7bbhb_02b_evBoxOk 6 ⟨899, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_3 :
    m7bbhb_02b_evBoxOk 6 ⟨901, 903, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_4 :
    m7bbhb_02b_evBoxOk 6 ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_5 :
    m7bbhb_02b_evBoxOk 6 ⟨907, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_6 :
    m7bbhb_02b_evBoxOk 6 ⟨911, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_7 :
    m7bbhb_02b_evBoxOk 6 ⟨915, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_8 :
    m7bbhb_02b_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_9 :
    m7bbhb_02b_evBoxOk 6 ⟨923, 927, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_10 :
    m7bbhb_02b_evBoxOk 6 ⟨927, 931, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_11 :
    m7bbhb_02b_evBoxOk 6 ⟨931, 935, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_12 :
    m7bbhb_02b_evBoxOk 6 ⟨935, 939, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_13 :
    m7bbhb_02b_evBoxOk 6 ⟨939, 943, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_14 :
    m7bbhb_02b_evBoxOk 6 ⟨943, 947, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_15 :
    m7bbhb_02b_evBoxOk 6 ⟨947, 951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_16 :
    m7bbhb_02b_evBoxOk 6 ⟨951, 955, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_17 :
    m7bbhb_02b_evBoxOk 6 ⟨955, 959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_18 :
    m7bbhb_02b_evBoxOk 6 ⟨959, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_19 :
    m7bbhb_02b_evBoxOk 6 ⟨963, 967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_20 :
    m7bbhb_02b_evBoxOk 6 ⟨967, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_21 :
    m7bbhb_02b_evBoxOk 6 ⟨971, 975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_22 :
    m7bbhb_02b_evBoxOk 6 ⟨975, 979, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_23 :
    m7bbhb_02b_evBoxOk 6 ⟨979, 983, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_24 :
    m7bbhb_02b_evBoxOk 6 ⟨983, 987, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_25 :
    m7bbhb_02b_evBoxOk 6 ⟨987, 991, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_26 :
    m7bbhb_02b_evBoxOk 6 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_27 :
    m7bbhb_02b_evBoxOk 6 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_28 :
    m7bbhb_02b_evBoxOk 6 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_29 :
    m7bbhb_02b_evBoxOk 6 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_30 :
    m7bbhb_02b_evBoxOk 6 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_31 :
    m7bbhb_02b_evBoxOk 6 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_32 :
    m7bbhb_02b_evBoxOk 6 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_33 :
    m7bbhb_02b_evBoxOk 6 ⟨1019, 1023, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_34 :
    m7bbhb_02b_evBoxOk 6 ⟨1023, 1027, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_35 :
    m7bbhb_02b_evBoxOk 6 ⟨1027, 1031, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_36 :
    m7bbhb_02b_evBoxOk 6 ⟨1031, 1035, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_37 :
    m7bbhb_02b_evBoxOk 6 ⟨1035, 1039, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_38 :
    m7bbhb_02b_evBoxOk 6 ⟨1039, 1043, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_39 :
    m7bbhb_02b_evBoxOk 6 ⟨1043, 1047, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_40 :
    m7bbhb_02b_evBoxOk 6 ⟨1047, 1051, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_41 :
    m7bbhb_02b_evBoxOk 6 ⟨1051, 1055, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_42 :
    m7bbhb_02b_evBoxOk 6 ⟨1055, 1059, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_43 :
    m7bbhb_02b_evBoxOk 6 ⟨1059, 1063, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_44 :
    m7bbhb_02b_evBoxOk 6 ⟨1063, 1067, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_45 :
    m7bbhb_02b_evBoxOk 6 ⟨1067, 1071, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_46 :
    m7bbhb_02b_evBoxOk 6 ⟨1071, 1075, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_47 :
    m7bbhb_02b_evBoxOk 6 ⟨1075, 1083, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_48 :
    m7bbhb_02b_evBoxOk 6 ⟨1083, 1091, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_49 :
    m7bbhb_02b_evBoxOk 6 ⟨1091, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_50 :
    m7bbhb_02b_evBoxOk 6 ⟨1099, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_51 :
    m7bbhb_02b_evBoxOk 6 ⟨1107, 1111, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_52 :
    m7bbhb_02b_evBoxOk 6 ⟨1111, 1115, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_53 :
    m7bbhb_02b_evBoxOk 6 ⟨1115, 1119, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_54 :
    m7bbhb_02b_evBoxOk 6 ⟨1119, 1123, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_55 :
    m7bbhb_02b_evBoxOk 6 ⟨1123, 1127, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_56 :
    m7bbhb_02b_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_57 :
    m7bbhb_02b_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_58 :
    m7bbhb_02b_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_59 :
    m7bbhb_02b_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_60 :
    m7bbhb_02b_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_61 :
    m7bbhb_02b_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_62 :
    m7bbhb_02b_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_63 :
    m7bbhb_02b_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_64 :
    m7bbhb_02b_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_65 :
    m7bbhb_02b_evBoxOk 6 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_66 :
    m7bbhb_02b_evBoxOk 6 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_67 :
    m7bbhb_02b_evBoxOk 6 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_68 :
    m7bbhb_02b_evBoxOk 6 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_69 :
    m7bbhb_02b_evBoxOk 6 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_70 :
    m7bbhb_02b_evBoxOk 6 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_71 :
    m7bbhb_02b_evBoxOk 6 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_72 :
    m7bbhb_02b_evBoxOk 6 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_73 :
    m7bbhb_02b_evBoxOk 6 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_74 :
    m7bbhb_02b_evBoxOk 6 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_75 :
    m7bbhb_02b_evBoxOk 6 ⟨1203, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_76 :
    m7bbhb_02b_evBoxOk 6 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_77 :
    m7bbhb_02b_evBoxOk 6 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_78 :
    m7bbhb_02b_evBoxOk 6 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_79 :
    m7bbhb_02b_evBoxOk 6 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_80 :
    m7bbhb_02b_evBoxOk 6 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_81 :
    m7bbhb_02b_evBoxOk 6 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_82 :
    m7bbhb_02b_evBoxOk 6 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_83 :
    m7bbhb_02b_evBoxOk 6 ⟨1219, 1221, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_84 :
    m7bbhb_02b_evBoxOk 6 ⟨1221, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_85 :
    m7bbhb_02b_evBoxOk 6 ⟨1223, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_86 :
    m7bbhb_02b_evBoxOk 6 ⟨1225, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_87 :
    m7bbhb_02b_evBoxOk 6 ⟨1227, 1229, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_88 :
    m7bbhb_02b_evBoxOk 6 ⟨1229, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_89 :
    m7bbhb_02b_evBoxOk 6 ⟨1231, 1233, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_90 :
    m7bbhb_02b_evBoxOk 6 ⟨1233, 1235, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_91 :
    m7bbhb_02b_evBoxOk 6 ⟨1235, 1237, 128, 20, 9, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_92 :
    m7bbhb_02b_evBoxOk 6 ⟨1237, 1238, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_93 :
    m7bbhb_02b_evBoxOk 6 ⟨1238, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_94 :
    m7bbhb_02b_evBoxOk 6 ⟨1239, 1240, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_95 :
    m7bbhb_02b_evBoxOk 6 ⟨1240, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_96 :
    m7bbhb_02b_evBoxOk 6 ⟨1241, 1242, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_97 :
    m7bbhb_02b_evBoxOk 6 ⟨1242, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_98 :
    m7bbhb_02b_evBoxOk 6 ⟨1243, 1244, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_99 :
    m7bbhb_02b_evBoxOk 6 ⟨1244, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_100 :
    m7bbhb_02b_evBoxOk 6 ⟨1245, 1246, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_101 :
    m7bbhb_02b_evBoxOk 6 ⟨1246, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_102 :
    m7bbhb_02b_evBoxOk 6 ⟨1247, 1248, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_103 :
    m7bbhb_02b_evBoxOk 6 ⟨1248, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_104 :
    m7bbhb_02b_evBoxOk 6 ⟨1249, 1250, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_105 :
    m7bbhb_02b_evBoxOk 6 ⟨1250, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_106 :
    m7bbhb_02b_evBoxOk 6 ⟨1251, 1252, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_107 :
    m7bbhb_02b_evBoxOk 6 ⟨1252, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_108 :
    m7bbhb_02b_evBoxOk 6 ⟨1253, 1254, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_109 :
    m7bbhb_02b_evBoxOk 6 ⟨627, 628, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_110 :
    m7bbhb_02b_evBoxOk 6 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_111 :
    m7bbhb_02b_evBoxOk 6 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_112 :
    m7bbhb_02b_evBoxOk 6 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_113 :
    m7bbhb_02b_evBoxOk 6 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_114 :
    m7bbhb_02b_evBoxOk 6 ⟨632, 633, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_115 :
    m7bbhb_02b_evBoxOk 6 ⟨633, 634, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_116 :
    m7bbhb_02b_evBoxOk 6 ⟨634, 635, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_117 :
    m7bbhb_02b_evBoxOk 6 ⟨635, 636, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_118 :
    m7bbhb_02b_evBoxOk 6 ⟨636, 637, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_119 :
    m7bbhb_02b_evBoxOk 6 ⟨637, 638, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_120 :
    m7bbhb_02b_evBoxOk 6 ⟨638, 639, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_121 :
    m7bbhb_02b_evBoxOk 6 ⟨639, 640, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_122 :
    m7bbhb_02b_evBoxOk 6 ⟨640, 641, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_123 :
    m7bbhb_02b_evBoxOk 6 ⟨641, 642, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_124 :
    m7bbhb_02b_evBoxOk 6 ⟨642, 643, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_125 :
    m7bbhb_02b_evBoxOk 6 ⟨643, 644, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_126 :
    m7bbhb_02b_evBoxOk 6 ⟨322, 323, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_127 :
    m7bbhb_02b_evBoxOk 6 ⟨323, 324, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_128 :
    m7bbhb_02b_evBoxOk 6 ⟨324, 325, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_129 :
    m7bbhb_02b_evBoxOk 6 ⟨325, 326, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_130 :
    m7bbhb_02b_evBoxOk 6 ⟨326, 327, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_131 :
    m7bbhb_02b_evBoxOk 6 ⟨327, 328, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_132 :
    m7bbhb_02b_evBoxOk 6 ⟨328, 329, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_133 :
    m7bbhb_02b_evBoxOk 6 ⟨329, 330, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_134 :
    m7bbhb_02b_evBoxOk 6 ⟨330, 331, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_135 :
    m7bbhb_02b_evBoxOk 6 ⟨331, 332, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_136 :
    m7bbhb_02b_evBoxOk 6 ⟨332, 333, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_137 :
    m7bbhb_02b_evBoxOk 6 ⟨333, 334, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_138 :
    m7bbhb_02b_evBoxOk 6 ⟨334, 335, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_139 :
    m7bbhb_02b_evBoxOk 6 ⟨335, 336, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_140 :
    m7bbhb_02b_evBoxOk 6 ⟨336, 337, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_141 :
    m7bbhb_02b_evBoxOk 6 ⟨337, 338, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_142 :
    m7bbhb_02b_evBoxOk 6 ⟨338, 339, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_143 :
    m7bbhb_02b_evBoxOk 6 ⟨339, 340, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_144 :
    m7bbhb_02b_evBoxOk 6 ⟨340, 341, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_145 :
    m7bbhb_02b_evBoxOk 6 ⟨341, 342, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_146 :
    m7bbhb_02b_evBoxOk 6 ⟨342, 343, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_147 :
    m7bbhb_02b_evBoxOk 6 ⟨343, 344, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_148 :
    m7bbhb_02b_evBoxOk 6 ⟨344, 345, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_149 :
    m7bbhb_02b_evBoxOk 6 ⟨345, 347, 32, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_150 :
    m7bbhb_02b_evBoxOk 6 ⟨347, 349, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_151 :
    m7bbhb_02b_evBoxOk 6 ⟨349, 351, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_152 :
    m7bbhb_02b_evBoxOk 6 ⟨351, 353, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_153 :
    m7bbhb_02b_evBoxOk 6 ⟨353, 355, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_154 :
    m7bbhb_02b_evBoxOk 6 ⟨355, 357, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_155 :
    m7bbhb_02b_evBoxOk 6 ⟨357, 359, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_156 :
    m7bbhb_02b_evBoxOk 6 ⟨359, 361, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_157 :
    m7bbhb_02b_evBoxOk 6 ⟨361, 363, 32, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_158 :
    m7bbhb_02b_evBoxOk 6 ⟨363, 365, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_159 :
    m7bbhb_02b_evBoxOk 6 ⟨365, 367, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_160 :
    m7bbhb_02b_evBoxOk 6 ⟨367, 369, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_161 :
    m7bbhb_02b_evBoxOk 6 ⟨369, 371, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_162 :
    m7bbhb_02b_evBoxOk 6 ⟨371, 373, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_163 :
    m7bbhb_02b_evBoxOk 6 ⟨373, 375, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_164 :
    m7bbhb_02b_evBoxOk 6 ⟨375, 377, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_165 :
    m7bbhb_02b_evBoxOk 6 ⟨377, 379, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_166 :
    m7bbhb_02b_evBoxOk 6 ⟨379, 381, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_167 :
    m7bbhb_02b_evBoxOk 6 ⟨381, 383, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_168 :
    m7bbhb_02b_evBoxOk 6 ⟨383, 385, 32, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_169 :
    m7bbhb_02b_evBoxOk 6 ⟨385, 387, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_170 :
    m7bbhb_02b_evBoxOk 6 ⟨387, 389, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_171 :
    m7bbhb_02b_evBoxOk 6 ⟨389, 391, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_172 :
    m7bbhb_02b_evBoxOk 6 ⟨391, 393, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_173 :
    m7bbhb_02b_evBoxOk 6 ⟨393, 395, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_174 :
    m7bbhb_02b_evBoxOk 6 ⟨395, 397, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_175 :
    m7bbhb_02b_evBoxOk 6 ⟨397, 399, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_176 :
    m7bbhb_02b_evBoxOk 6 ⟨399, 401, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_177 :
    m7bbhb_02b_evBoxOk 6 ⟨401, 403, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_178 :
    m7bbhb_02b_evBoxOk 6 ⟨403, 405, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_179 :
    m7bbhb_02b_evBoxOk 6 ⟨405, 407, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_180 :
    m7bbhb_02b_evBoxOk 6 ⟨407, 409, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_181 :
    m7bbhb_02b_evBoxOk 6 ⟨409, 411, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_182 :
    m7bbhb_02b_evBoxOk 6 ⟨411, 413, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_183 :
    m7bbhb_02b_evBoxOk 6 ⟨413, 415, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_184 :
    m7bbhb_02b_evBoxOk 6 ⟨415, 417, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_185 :
    m7bbhb_02b_evBoxOk 6 ⟨417, 421, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_186 :
    m7bbhb_02b_evBoxOk 6 ⟨421, 425, 32, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_187 :
    m7bbhb_02b_evBoxOk 6 ⟨425, 429, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_188 :
    m7bbhb_02b_evBoxOk 6 ⟨429, 433, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_189 :
    m7bbhb_02b_evBoxOk 6 ⟨433, 437, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_190 :
    m7bbhb_02b_evBoxOk 6 ⟨437, 441, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_191 :
    m7bbhb_02b_evBoxOk 6 ⟨441, 445, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_192 :
    m7bbhb_02b_evBoxOk 6 ⟨445, 449, 32, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_193 :
    m7bbhb_02b_evBoxOk 6 ⟨449, 453, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_194 :
    m7bbhb_02b_evBoxOk 6 ⟨453, 457, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_195 :
    m7bbhb_02b_evBoxOk 6 ⟨457, 461, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_196 :
    m7bbhb_02b_evBoxOk 6 ⟨461, 465, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_197 :
    m7bbhb_02b_evBoxOk 6 ⟨465, 469, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_198 :
    m7bbhb_02b_evBoxOk 6 ⟨469, 473, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_199 :
    m7bbhb_02b_evBoxOk 6 ⟨473, 477, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_200 :
    m7bbhb_02b_evBoxOk 6 ⟨477, 481, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_201 :
    m7bbhb_02b_evBoxOk 6 ⟨481, 485, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_202 :
    m7bbhb_02b_evBoxOk 6 ⟨485, 489, 32, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_203 :
    m7bbhb_02b_evBoxOk 6 ⟨489, 493, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_204 :
    m7bbhb_02b_evBoxOk 6 ⟨493, 497, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_205 :
    m7bbhb_02b_evBoxOk 6 ⟨497, 501, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_206 :
    m7bbhb_02b_evBoxOk 6 ⟨501, 505, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_207 :
    m7bbhb_02b_evBoxOk 6 ⟨505, 509, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_208 :
    m7bbhb_02b_evBoxOk 6 ⟨509, 513, 32, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_209 :
    m7bbhb_02b_evBoxOk 6 ⟨513, 521, 32, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_210 :
    m7bbhb_02b_evBoxOk 6 ⟨521, 529, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_211 :
    m7bbhb_02b_evBoxOk 6 ⟨529, 537, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_212 :
    m7bbhb_02b_evBoxOk 6 ⟨537, 545, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_213 :
    m7bbhb_02b_evBoxOk 6 ⟨545, 553, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_214 :
    m7bbhb_02b_evBoxOk 6 ⟨553, 561, 32, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_215 :
    m7bbhb_02b_evBoxOk 6 ⟨561, 569, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_216 :
    m7bbhb_02b_evBoxOk 6 ⟨569, 577, 32, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_217 :
    m7bbhb_02b_evBoxOk 6 ⟨577, 585, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_218 :
    m7bbhb_02b_evBoxOk 6 ⟨585, 593, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_219 :
    m7bbhb_02b_evBoxOk 6 ⟨593, 601, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_220 :
    m7bbhb_02b_evBoxOk 6 ⟨601, 609, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_221 :
    m7bbhb_02b_evBoxOk 6 ⟨609, 617, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_222 :
    m7bbhb_02b_evBoxOk 6 ⟨617, 625, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_223 :
    m7bbhb_02b_evBoxOk 6 ⟨625, 633, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_224 :
    m7bbhb_02b_evBoxOk 6 ⟨633, 641, 32, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_225 :
    m7bbhb_02b_evBoxOk 6 ⟨641, 649, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_226 :
    m7bbhb_02b_evBoxOk 6 ⟨649, 657, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_227 :
    m7bbhb_02b_evBoxOk 6 ⟨657, 665, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_228 :
    m7bbhb_02b_evBoxOk 6 ⟨665, 681, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_229 :
    m7bbhb_02b_evBoxOk 6 ⟨681, 697, 32, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_230 :
    m7bbhb_02b_evBoxOk 6 ⟨697, 713, 32, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_231 :
    m7bbhb_02b_evBoxOk 6 ⟨713, 729, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_232 :
    m7bbhb_02b_evBoxOk 6 ⟨729, 745, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_233 :
    m7bbhb_02b_evBoxOk 6 ⟨745, 761, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_234 :
    m7bbhb_02b_evBoxOk 6 ⟨761, 777, 32, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_235 :
    m7bbhb_02b_evBoxOk 6 ⟨777, 793, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_236 :
    m7bbhb_02b_evBoxOk 6 ⟨793, 809, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_237 :
    m7bbhb_02b_evBoxOk 6 ⟨809, 825, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_238 :
    m7bbhb_02b_evBoxOk 6 ⟨825, 841, 32, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_239 :
    m7bbhb_02b_evBoxOk 6 ⟨841, 857, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_240 :
    m7bbhb_02b_evBoxOk 6 ⟨857, 873, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_241 :
    m7bbhb_02b_evBoxOk 6 ⟨873, 889, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_242 :
    m7bbhb_02b_evBoxOk 6 ⟨889, 905, 32, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_243 :
    m7bbhb_02b_evBoxOk 6 ⟨905, 921, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_244 :
    m7bbhb_02b_evBoxOk 6 ⟨921, 937, 32, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_245 :
    m7bbhb_02b_evBoxOk 6 ⟨937, 953, 32, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_246 :
    m7bbhb_02b_evBoxOk 6 ⟨953, 969, 32, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_247 :
    m7bbhb_02b_evBoxOk 6 ⟨969, 1001, 32, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_248 :
    m7bbhb_02b_evBoxOk 6 ⟨1001, 1033, 32, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_249 :
    m7bbhb_02b_evBoxOk 6 ⟨1033, 1065, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_250 :
    m7bbhb_02b_evBoxOk 6 ⟨1065, 1097, 32, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_251 :
    m7bbhb_02b_evBoxOk 6 ⟨1097, 1129, 32, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_252 :
    m7bbhb_02b_evBoxOk 6 ⟨1129, 1161, 32, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_253 :
    m7bbhb_02b_evBoxOk 6 ⟨1161, 1193, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_254 :
    m7bbhb_02b_evBoxOk 6 ⟨1193, 1225, 32, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_255 :
    m7bbhb_02b_evBoxOk 6 ⟨1225, 1257, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_256 :
    m7bbhb_02b_evBoxOk 6 ⟨1257, 1289, 32, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_257 :
    m7bbhb_02b_evBoxOk 6 ⟨1289, 1321, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_258 :
    m7bbhb_02b_evBoxOk 6 ⟨1321, 1353, 32, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_259 :
    m7bbhb_02b_evBoxOk 6 ⟨1353, 1385, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_260 :
    m7bbhb_02b_evBoxOk 6 ⟨1385, 1417, 32, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_261 :
    m7bbhb_02b_evBoxOk 6 ⟨1417, 1449, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_262 :
    m7bbhb_02b_evBoxOk 6 ⟨1449, 1481, 32, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_263 :
    m7bbhb_02b_evBoxOk 6 ⟨1481, 1536, 32, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbhb_02b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      1143 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      7 1 (m7bbhb_02b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_59 <|
  hr
private theorem m7bbhb_02b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      638 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      1143 128 (m7bbhb_02b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_119 <|
  hr
private theorem m7bbhb_02b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      407 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      638 64 (m7bbhb_02b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_179 <|
  hr
private theorem m7bbhb_02b_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      857 32 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      407 32 (m7bbhb_02b_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_239 <|
  hr
private theorem m7bbhb_02b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      857 32 m7bbhb_02b_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbhb_02b_ev6_263 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbhb_02b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhb_02b_m11 m7bbhb_02b_m12 m7bbhb_02b_m22
      m7bbhb_02b_m11Col m7bbhb_02b_m12Col m7bbhb_02b_m22Col
      m7bbhb_02b_hsI m7bbhb_02b_hσI m7bbhb_02b_heI
      6 48 1
      7 1 m7bbhb_02b_ev6_boxes = true :=
  m7bbhb_02b_ev6_ok_s0 <|
  m7bbhb_02b_ev6_ok_s1 <|
  m7bbhb_02b_ev6_ok_s2 <|
  m7bbhb_02b_ev6_ok_s3 <|
  m7bbhb_02b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
