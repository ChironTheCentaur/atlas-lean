/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S2T0700baCore

/-!
# Mixed Even Chunk 3 for `[0.51805,0.518225]x[1.3955,1.396]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6s2t7_00ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2t7_00ba_ev6_0 :
    b6s2t7_00ba_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_1 :
    b6s2t7_00ba_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_2 :
    b6s2t7_00ba_evBoxOk 6 ⟨1794, 1795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_3 :
    b6s2t7_00ba_evBoxOk 6 ⟨1795, 1796, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_4 :
    b6s2t7_00ba_evBoxOk 6 ⟨898, 899, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_5 :
    b6s2t7_00ba_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_6 :
    b6s2t7_00ba_evBoxOk 6 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_7 :
    b6s2t7_00ba_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_8 :
    b6s2t7_00ba_evBoxOk 6 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_9 :
    b6s2t7_00ba_evBoxOk 6 ⟨903, 905, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_10 :
    b6s2t7_00ba_evBoxOk 6 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_11 :
    b6s2t7_00ba_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_12 :
    b6s2t7_00ba_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_13 :
    b6s2t7_00ba_evBoxOk 6 ⟨911, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_14 :
    b6s2t7_00ba_evBoxOk 6 ⟨913, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_15 :
    b6s2t7_00ba_evBoxOk 6 ⟨915, 917, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_16 :
    b6s2t7_00ba_evBoxOk 6 ⟨917, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_17 :
    b6s2t7_00ba_evBoxOk 6 ⟨921, 925, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_18 :
    b6s2t7_00ba_evBoxOk 6 ⟨925, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_19 :
    b6s2t7_00ba_evBoxOk 6 ⟨929, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_20 :
    b6s2t7_00ba_evBoxOk 6 ⟨933, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_21 :
    b6s2t7_00ba_evBoxOk 6 ⟨937, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_22 :
    b6s2t7_00ba_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_23 :
    b6s2t7_00ba_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_24 :
    b6s2t7_00ba_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_25 :
    b6s2t7_00ba_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_26 :
    b6s2t7_00ba_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_27 :
    b6s2t7_00ba_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_28 :
    b6s2t7_00ba_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_29 :
    b6s2t7_00ba_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_30 :
    b6s2t7_00ba_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_31 :
    b6s2t7_00ba_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_32 :
    b6s2t7_00ba_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_33 :
    b6s2t7_00ba_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_34 :
    b6s2t7_00ba_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_35 :
    b6s2t7_00ba_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_36 :
    b6s2t7_00ba_evBoxOk 6 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_37 :
    b6s2t7_00ba_evBoxOk 6 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_38 :
    b6s2t7_00ba_evBoxOk 6 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_39 :
    b6s2t7_00ba_evBoxOk 6 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_40 :
    b6s2t7_00ba_evBoxOk 6 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_41 :
    b6s2t7_00ba_evBoxOk 6 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_42 :
    b6s2t7_00ba_evBoxOk 6 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_43 :
    b6s2t7_00ba_evBoxOk 6 ⟨1025, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_44 :
    b6s2t7_00ba_evBoxOk 6 ⟨1029, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_45 :
    b6s2t7_00ba_evBoxOk 6 ⟨1033, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_46 :
    b6s2t7_00ba_evBoxOk 6 ⟨1037, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_47 :
    b6s2t7_00ba_evBoxOk 6 ⟨1041, 1045, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_48 :
    b6s2t7_00ba_evBoxOk 6 ⟨1045, 1049, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_49 :
    b6s2t7_00ba_evBoxOk 6 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_50 :
    b6s2t7_00ba_evBoxOk 6 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_51 :
    b6s2t7_00ba_evBoxOk 6 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_52 :
    b6s2t7_00ba_evBoxOk 6 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_53 :
    b6s2t7_00ba_evBoxOk 6 ⟨1057, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_54 :
    b6s2t7_00ba_evBoxOk 6 ⟨1059, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_55 :
    b6s2t7_00ba_evBoxOk 6 ⟨1061, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_56 :
    b6s2t7_00ba_evBoxOk 6 ⟨1063, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_57 :
    b6s2t7_00ba_evBoxOk 6 ⟨1065, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_58 :
    b6s2t7_00ba_evBoxOk 6 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_59 :
    b6s2t7_00ba_evBoxOk 6 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_60 :
    b6s2t7_00ba_evBoxOk 6 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_61 :
    b6s2t7_00ba_evBoxOk 6 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_62 :
    b6s2t7_00ba_evBoxOk 6 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_63 :
    b6s2t7_00ba_evBoxOk 6 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_64 :
    b6s2t7_00ba_evBoxOk 6 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_65 :
    b6s2t7_00ba_evBoxOk 6 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_66 :
    b6s2t7_00ba_evBoxOk 6 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_67 :
    b6s2t7_00ba_evBoxOk 6 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_68 :
    b6s2t7_00ba_evBoxOk 6 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_69 :
    b6s2t7_00ba_evBoxOk 6 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_70 :
    b6s2t7_00ba_evBoxOk 6 ⟨1091, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_71 :
    b6s2t7_00ba_evBoxOk 6 ⟨1093, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_72 :
    b6s2t7_00ba_evBoxOk 6 ⟨1095, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_73 :
    b6s2t7_00ba_evBoxOk 6 ⟨1097, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_74 :
    b6s2t7_00ba_evBoxOk 6 ⟨1099, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_75 :
    b6s2t7_00ba_evBoxOk 6 ⟨1101, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_76 :
    b6s2t7_00ba_evBoxOk 6 ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_77 :
    b6s2t7_00ba_evBoxOk 6 ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_78 :
    b6s2t7_00ba_evBoxOk 6 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_79 :
    b6s2t7_00ba_evBoxOk 6 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_80 :
    b6s2t7_00ba_evBoxOk 6 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_81 :
    b6s2t7_00ba_evBoxOk 6 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_82 :
    b6s2t7_00ba_evBoxOk 6 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_83 :
    b6s2t7_00ba_evBoxOk 6 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_84 :
    b6s2t7_00ba_evBoxOk 6 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_85 :
    b6s2t7_00ba_evBoxOk 6 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_86 :
    b6s2t7_00ba_evBoxOk 6 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_87 :
    b6s2t7_00ba_evBoxOk 6 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_88 :
    b6s2t7_00ba_evBoxOk 6 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_89 :
    b6s2t7_00ba_evBoxOk 6 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_90 :
    b6s2t7_00ba_evBoxOk 6 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_91 :
    b6s2t7_00ba_evBoxOk 6 ⟨1163, 1167, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_92 :
    b6s2t7_00ba_evBoxOk 6 ⟨1167, 1171, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_93 :
    b6s2t7_00ba_evBoxOk 6 ⟨1171, 1175, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_94 :
    b6s2t7_00ba_evBoxOk 6 ⟨1175, 1179, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_95 :
    b6s2t7_00ba_evBoxOk 6 ⟨1179, 1183, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_96 :
    b6s2t7_00ba_evBoxOk 6 ⟨1183, 1187, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_97 :
    b6s2t7_00ba_evBoxOk 6 ⟨1187, 1191, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_98 :
    b6s2t7_00ba_evBoxOk 6 ⟨1191, 1195, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_99 :
    b6s2t7_00ba_evBoxOk 6 ⟨1195, 1199, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_100 :
    b6s2t7_00ba_evBoxOk 6 ⟨1199, 1203, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_101 :
    b6s2t7_00ba_evBoxOk 6 ⟨1203, 1207, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_102 :
    b6s2t7_00ba_evBoxOk 6 ⟨1207, 1211, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_103 :
    b6s2t7_00ba_evBoxOk 6 ⟨1211, 1215, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_104 :
    b6s2t7_00ba_evBoxOk 6 ⟨1215, 1219, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_105 :
    b6s2t7_00ba_evBoxOk 6 ⟨1219, 1223, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_106 :
    b6s2t7_00ba_evBoxOk 6 ⟨1223, 1227, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_107 :
    b6s2t7_00ba_evBoxOk 6 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_108 :
    b6s2t7_00ba_evBoxOk 6 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_109 :
    b6s2t7_00ba_evBoxOk 6 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_110 :
    b6s2t7_00ba_evBoxOk 6 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_111 :
    b6s2t7_00ba_evBoxOk 6 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_112 :
    b6s2t7_00ba_evBoxOk 6 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_113 :
    b6s2t7_00ba_evBoxOk 6 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_114 :
    b6s2t7_00ba_evBoxOk 6 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_115 :
    b6s2t7_00ba_evBoxOk 6 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_116 :
    b6s2t7_00ba_evBoxOk 6 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_117 :
    b6s2t7_00ba_evBoxOk 6 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_118 :
    b6s2t7_00ba_evBoxOk 6 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_119 :
    b6s2t7_00ba_evBoxOk 6 ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_120 :
    b6s2t7_00ba_evBoxOk 6 ⟨1279, 1283, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_121 :
    b6s2t7_00ba_evBoxOk 6 ⟨1283, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_122 :
    b6s2t7_00ba_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_123 :
    b6s2t7_00ba_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_124 :
    b6s2t7_00ba_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_125 :
    b6s2t7_00ba_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_126 :
    b6s2t7_00ba_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_127 :
    b6s2t7_00ba_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_128 :
    b6s2t7_00ba_evBoxOk 6 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_129 :
    b6s2t7_00ba_evBoxOk 6 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_130 :
    b6s2t7_00ba_evBoxOk 6 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_131 :
    b6s2t7_00ba_evBoxOk 6 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_132 :
    b6s2t7_00ba_evBoxOk 6 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_133 :
    b6s2t7_00ba_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_134 :
    b6s2t7_00ba_evBoxOk 6 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_135 :
    b6s2t7_00ba_evBoxOk 6 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_136 :
    b6s2t7_00ba_evBoxOk 6 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_137 :
    b6s2t7_00ba_evBoxOk 6 ⟨1317, 1319, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_138 :
    b6s2t7_00ba_evBoxOk 6 ⟨1319, 1320, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_139 :
    b6s2t7_00ba_evBoxOk 6 ⟨1320, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_140 :
    b6s2t7_00ba_evBoxOk 6 ⟨1321, 1322, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_141 :
    b6s2t7_00ba_evBoxOk 6 ⟨1322, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_142 :
    b6s2t7_00ba_evBoxOk 6 ⟨1323, 1324, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_143 :
    b6s2t7_00ba_evBoxOk 6 ⟨1324, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_144 :
    b6s2t7_00ba_evBoxOk 6 ⟨1325, 1326, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_145 :
    b6s2t7_00ba_evBoxOk 6 ⟨1326, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_146 :
    b6s2t7_00ba_evBoxOk 6 ⟨1327, 1328, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_147 :
    b6s2t7_00ba_evBoxOk 6 ⟨1328, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_148 :
    b6s2t7_00ba_evBoxOk 6 ⟨1329, 1330, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_149 :
    b6s2t7_00ba_evBoxOk 6 ⟨1330, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_150 :
    b6s2t7_00ba_evBoxOk 6 ⟨1331, 1332, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_151 :
    b6s2t7_00ba_evBoxOk 6 ⟨1332, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_152 :
    b6s2t7_00ba_evBoxOk 6 ⟨1333, 1334, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_153 :
    b6s2t7_00ba_evBoxOk 6 ⟨1334, 1335, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_154 :
    b6s2t7_00ba_evBoxOk 6 ⟨1335, 1336, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_155 :
    b6s2t7_00ba_evBoxOk 6 ⟨1336, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_156 :
    b6s2t7_00ba_evBoxOk 6 ⟨1337, 1338, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_157 :
    b6s2t7_00ba_evBoxOk 6 ⟨1338, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_158 :
    b6s2t7_00ba_evBoxOk 6 ⟨1339, 1341, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_159 :
    b6s2t7_00ba_evBoxOk 6 ⟨1341, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_160 :
    b6s2t7_00ba_evBoxOk 6 ⟨1343, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_161 :
    b6s2t7_00ba_evBoxOk 6 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_162 :
    b6s2t7_00ba_evBoxOk 6 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_163 :
    b6s2t7_00ba_evBoxOk 6 ⟨1349, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_164 :
    b6s2t7_00ba_evBoxOk 6 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_165 :
    b6s2t7_00ba_evBoxOk 6 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_166 :
    b6s2t7_00ba_evBoxOk 6 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_167 :
    b6s2t7_00ba_evBoxOk 6 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_168 :
    b6s2t7_00ba_evBoxOk 6 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_169 :
    b6s2t7_00ba_evBoxOk 6 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_170 :
    b6s2t7_00ba_evBoxOk 6 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_171 :
    b6s2t7_00ba_evBoxOk 6 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_172 :
    b6s2t7_00ba_evBoxOk 6 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_173 :
    b6s2t7_00ba_evBoxOk 6 ⟨1369, 1373, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_174 :
    b6s2t7_00ba_evBoxOk 6 ⟨1373, 1377, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_175 :
    b6s2t7_00ba_evBoxOk 6 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_176 :
    b6s2t7_00ba_evBoxOk 6 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_177 :
    b6s2t7_00ba_evBoxOk 6 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_178 :
    b6s2t7_00ba_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_179 :
    b6s2t7_00ba_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_180 :
    b6s2t7_00ba_evBoxOk 6 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_181 :
    b6s2t7_00ba_evBoxOk 6 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_182 :
    b6s2t7_00ba_evBoxOk 6 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_183 :
    b6s2t7_00ba_evBoxOk 6 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_184 :
    b6s2t7_00ba_evBoxOk 6 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_185 :
    b6s2t7_00ba_evBoxOk 6 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_186 :
    b6s2t7_00ba_evBoxOk 6 ⟨1421, 1425, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_187 :
    b6s2t7_00ba_evBoxOk 6 ⟨1425, 1429, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_188 :
    b6s2t7_00ba_evBoxOk 6 ⟨1429, 1433, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_189 :
    b6s2t7_00ba_evBoxOk 6 ⟨1433, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_190 :
    b6s2t7_00ba_evBoxOk 6 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_191 :
    b6s2t7_00ba_evBoxOk 6 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_192 :
    b6s2t7_00ba_evBoxOk 6 ⟨1445, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_193 :
    b6s2t7_00ba_evBoxOk 6 ⟨1449, 1457, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_194 :
    b6s2t7_00ba_evBoxOk 6 ⟨1457, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_195 :
    b6s2t7_00ba_evBoxOk 6 ⟨1465, 1473, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_196 :
    b6s2t7_00ba_evBoxOk 6 ⟨1473, 1481, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_197 :
    b6s2t7_00ba_evBoxOk 6 ⟨1481, 1489, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_198 :
    b6s2t7_00ba_evBoxOk 6 ⟨1489, 1497, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_199 :
    b6s2t7_00ba_evBoxOk 6 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_200 :
    b6s2t7_00ba_evBoxOk 6 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_201 :
    b6s2t7_00ba_evBoxOk 6 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_202 :
    b6s2t7_00ba_evBoxOk 6 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_203 :
    b6s2t7_00ba_evBoxOk 6 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_204 :
    b6s2t7_00ba_evBoxOk 6 ⟨1537, 1545, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_205 :
    b6s2t7_00ba_evBoxOk 6 ⟨1545, 1553, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_206 :
    b6s2t7_00ba_evBoxOk 6 ⟨1553, 1561, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_207 :
    b6s2t7_00ba_evBoxOk 6 ⟨1561, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_208 :
    b6s2t7_00ba_evBoxOk 6 ⟨1569, 1577, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_209 :
    b6s2t7_00ba_evBoxOk 6 ⟨1577, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_210 :
    b6s2t7_00ba_evBoxOk 6 ⟨1585, 1593, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_211 :
    b6s2t7_00ba_evBoxOk 6 ⟨1593, 1601, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_212 :
    b6s2t7_00ba_evBoxOk 6 ⟨1601, 1609, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_213 :
    b6s2t7_00ba_evBoxOk 6 ⟨1609, 1617, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_214 :
    b6s2t7_00ba_evBoxOk 6 ⟨1617, 1625, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_215 :
    b6s2t7_00ba_evBoxOk 6 ⟨1625, 1633, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_216 :
    b6s2t7_00ba_evBoxOk 6 ⟨1633, 1641, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_217 :
    b6s2t7_00ba_evBoxOk 6 ⟨1641, 1657, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_218 :
    b6s2t7_00ba_evBoxOk 6 ⟨1657, 1673, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_219 :
    b6s2t7_00ba_evBoxOk 6 ⟨1673, 1689, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_220 :
    b6s2t7_00ba_evBoxOk 6 ⟨1689, 1705, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_221 :
    b6s2t7_00ba_evBoxOk 6 ⟨1705, 1721, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_222 :
    b6s2t7_00ba_evBoxOk 6 ⟨1721, 1737, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_223 :
    b6s2t7_00ba_evBoxOk 6 ⟨1737, 1753, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_224 :
    b6s2t7_00ba_evBoxOk 6 ⟨1753, 1769, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_225 :
    b6s2t7_00ba_evBoxOk 6 ⟨1769, 1785, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_226 :
    b6s2t7_00ba_evBoxOk 6 ⟨1785, 1801, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_227 :
    b6s2t7_00ba_evBoxOk 6 ⟨1801, 1817, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_228 :
    b6s2t7_00ba_evBoxOk 6 ⟨1817, 1833, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_229 :
    b6s2t7_00ba_evBoxOk 6 ⟨1833, 1849, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_230 :
    b6s2t7_00ba_evBoxOk 6 ⟨1849, 1865, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_231 :
    b6s2t7_00ba_evBoxOk 6 ⟨1865, 1881, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_232 :
    b6s2t7_00ba_evBoxOk 6 ⟨1881, 1897, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_233 :
    b6s2t7_00ba_evBoxOk 6 ⟨1897, 1913, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_234 :
    b6s2t7_00ba_evBoxOk 6 ⟨1913, 1929, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_235 :
    b6s2t7_00ba_evBoxOk 6 ⟨1929, 1945, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_236 :
    b6s2t7_00ba_evBoxOk 6 ⟨1945, 1961, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_237 :
    b6s2t7_00ba_evBoxOk 6 ⟨1961, 1977, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_238 :
    b6s2t7_00ba_evBoxOk 6 ⟨1977, 1993, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_239 :
    b6s2t7_00ba_evBoxOk 6 ⟨1993, 2009, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_240 :
    b6s2t7_00ba_evBoxOk 6 ⟨2009, 2041, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_241 :
    b6s2t7_00ba_evBoxOk 6 ⟨2041, 2073, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_242 :
    b6s2t7_00ba_evBoxOk 6 ⟨2073, 2105, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_243 :
    b6s2t7_00ba_evBoxOk 6 ⟨2105, 2137, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_244 :
    b6s2t7_00ba_evBoxOk 6 ⟨2137, 2169, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_245 :
    b6s2t7_00ba_evBoxOk 6 ⟨2169, 2201, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_246 :
    b6s2t7_00ba_evBoxOk 6 ⟨2201, 2233, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_247 :
    b6s2t7_00ba_evBoxOk 6 ⟨2233, 2265, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_248 :
    b6s2t7_00ba_evBoxOk 6 ⟨2265, 2297, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_249 :
    b6s2t7_00ba_evBoxOk 6 ⟨2297, 2329, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_250 :
    b6s2t7_00ba_evBoxOk 6 ⟨2329, 2361, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_251 :
    b6s2t7_00ba_evBoxOk 6 ⟨2361, 2393, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_252 :
    b6s2t7_00ba_evBoxOk 6 ⟨2393, 2425, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_253 :
    b6s2t7_00ba_evBoxOk 6 ⟨2425, 2457, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_254 :
    b6s2t7_00ba_evBoxOk 6 ⟨2457, 2489, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_255 :
    b6s2t7_00ba_evBoxOk 6 ⟨2489, 2521, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_256 :
    b6s2t7_00ba_evBoxOk 6 ⟨2521, 2553, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_257 :
    b6s2t7_00ba_evBoxOk 6 ⟨2553, 2585, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_258 :
    b6s2t7_00ba_evBoxOk 6 ⟨2585, 2649, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_259 :
    b6s2t7_00ba_evBoxOk 6 ⟨2649, 2713, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_260 :
    b6s2t7_00ba_evBoxOk 6 ⟨2713, 2777, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_261 :
    b6s2t7_00ba_evBoxOk 6 ⟨2777, 2841, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_262 :
    b6s2t7_00ba_evBoxOk 6 ⟨2841, 2905, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_263 :
    b6s2t7_00ba_evBoxOk 6 ⟨2905, 2969, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_264 :
    b6s2t7_00ba_evBoxOk 6 ⟨2969, 3033, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_265 :
    b6s2t7_00ba_evBoxOk 6 ⟨3033, 3097, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_266 :
    b6s2t7_00ba_evBoxOk 6 ⟨3097, 3161, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_267 :
    b6s2t7_00ba_evBoxOk 6 ⟨3161, 3225, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_268 :
    b6s2t7_00ba_evBoxOk 6 ⟨3225, 3289, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_269 :
    b6s2t7_00ba_evBoxOk 6 ⟨3289, 3353, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_270 :
    b6s2t7_00ba_evBoxOk 6 ⟨3353, 3417, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_271 :
    b6s2t7_00ba_evBoxOk 6 ⟨3417, 3481, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_272 :
    b6s2t7_00ba_evBoxOk 6 ⟨3481, 3545, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_273 :
    b6s2t7_00ba_evBoxOk 6 ⟨3545, 3609, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_274 :
    b6s2t7_00ba_evBoxOk 6 ⟨3609, 3673, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_275 :
    b6s2t7_00ba_evBoxOk 6 ⟨3673, 3737, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_276 :
    b6s2t7_00ba_evBoxOk 6 ⟨3737, 3865, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_277 :
    b6s2t7_00ba_evBoxOk 6 ⟨3865, 3993, 128, 9, 4, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_278 :
    b6s2t7_00ba_evBoxOk 6 ⟨3993, 4121, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_279 :
    b6s2t7_00ba_evBoxOk 6 ⟨4121, 4249, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_280 :
    b6s2t7_00ba_evBoxOk 6 ⟨4249, 4377, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_281 :
    b6s2t7_00ba_evBoxOk 6 ⟨4377, 4505, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_282 :
    b6s2t7_00ba_evBoxOk 6 ⟨4505, 4633, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_283 :
    b6s2t7_00ba_evBoxOk 6 ⟨4633, 4761, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_284 :
    b6s2t7_00ba_evBoxOk 6 ⟨4761, 4889, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_285 :
    b6s2t7_00ba_evBoxOk 6 ⟨4889, 5017, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_286 :
    b6s2t7_00ba_evBoxOk 6 ⟨5017, 5145, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_287 :
    b6s2t7_00ba_evBoxOk 6 ⟨5145, 5273, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_288 :
    b6s2t7_00ba_evBoxOk 6 ⟨5273, 5401, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_289 :
    b6s2t7_00ba_evBoxOk 6 ⟨5401, 5529, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_290 :
    b6s2t7_00ba_evBoxOk 6 ⟨5529, 5657, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_291 :
    b6s2t7_00ba_evBoxOk 6 ⟨5657, 5785, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_292 :
    b6s2t7_00ba_evBoxOk 6 ⟨5785, 5913, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_293 :
    b6s2t7_00ba_evBoxOk 6 ⟨5913, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6s2t7_00ba_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      1071 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      7 1 (b6s2t7_00ba_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_59 <|
  hr
private theorem b6s2t7_00ba_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      1279 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      1071 128 (b6s2t7_00ba_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_119 <|
  hr
private theorem b6s2t7_00ba_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      1397 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      1279 128 (b6s2t7_00ba_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_179 <|
  hr
private theorem b6s2t7_00ba_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      2009 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      1397 128 (b6s2t7_00ba_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_239 <|
  hr
private theorem b6s2t7_00ba_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      2009 128 b6s2t7_00ba_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6s2t7_00ba_ev6_293 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6s2t7_00ba_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2t7_00ba_m11 b6s2t7_00ba_m12 b6s2t7_00ba_m22
      b6s2t7_00ba_m11Col b6s2t7_00ba_m12Col b6s2t7_00ba_m22Col
      b6s2t7_00ba_hsI b6s2t7_00ba_hσI b6s2t7_00ba_heI
      6 48 1
      7 1 b6s2t7_00ba_ev6_boxes = true :=
  b6s2t7_00ba_ev6_ok_s0 <|
  b6s2t7_00ba_ev6_ok_s1 <|
  b6s2t7_00ba_ev6_ok_s2 <|
  b6s2t7_00ba_ev6_ok_s3 <|
  b6s2t7_00ba_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
