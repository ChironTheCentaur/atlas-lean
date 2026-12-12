/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T05U02Core

/-!
# Mixed Even Chunk 3 for `[0.5165,0.517]x[1.394,1.39425]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `m9t05u_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t05u_02_ev6_0 :
    m9t05u_02_evBoxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_1 :
    m9t05u_02_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_2 :
    m9t05u_02_evBoxOk 6 ⟨1794, 1795, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_3 :
    m9t05u_02_evBoxOk 6 ⟨1795, 1796, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_4 :
    m9t05u_02_evBoxOk 6 ⟨1796, 1797, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_5 :
    m9t05u_02_evBoxOk 6 ⟨1797, 1798, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_6 :
    m9t05u_02_evBoxOk 6 ⟨1798, 1799, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_7 :
    m9t05u_02_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_8 :
    m9t05u_02_evBoxOk 6 ⟨1800, 1801, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_9 :
    m9t05u_02_evBoxOk 6 ⟨1801, 1802, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_10 :
    m9t05u_02_evBoxOk 6 ⟨1802, 1803, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_11 :
    m9t05u_02_evBoxOk 6 ⟨1803, 1804, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_12 :
    m9t05u_02_evBoxOk 6 ⟨1804, 1805, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_13 :
    m9t05u_02_evBoxOk 6 ⟨1805, 1806, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_14 :
    m9t05u_02_evBoxOk 6 ⟨903, 904, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_15 :
    m9t05u_02_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_16 :
    m9t05u_02_evBoxOk 6 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_17 :
    m9t05u_02_evBoxOk 6 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_18 :
    m9t05u_02_evBoxOk 6 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_19 :
    m9t05u_02_evBoxOk 6 ⟨908, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_20 :
    m9t05u_02_evBoxOk 6 ⟨909, 911, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_21 :
    m9t05u_02_evBoxOk 6 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_22 :
    m9t05u_02_evBoxOk 6 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_23 :
    m9t05u_02_evBoxOk 6 ⟨915, 917, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_24 :
    m9t05u_02_evBoxOk 6 ⟨917, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_25 :
    m9t05u_02_evBoxOk 6 ⟨919, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_26 :
    m9t05u_02_evBoxOk 6 ⟨921, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_27 :
    m9t05u_02_evBoxOk 6 ⟨923, 925, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_28 :
    m9t05u_02_evBoxOk 6 ⟨925, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_29 :
    m9t05u_02_evBoxOk 6 ⟨927, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_30 :
    m9t05u_02_evBoxOk 6 ⟨929, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_31 :
    m9t05u_02_evBoxOk 6 ⟨931, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_32 :
    m9t05u_02_evBoxOk 6 ⟨933, 937, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_33 :
    m9t05u_02_evBoxOk 6 ⟨937, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_34 :
    m9t05u_02_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_35 :
    m9t05u_02_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_36 :
    m9t05u_02_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_37 :
    m9t05u_02_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_38 :
    m9t05u_02_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_39 :
    m9t05u_02_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_40 :
    m9t05u_02_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_41 :
    m9t05u_02_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_42 :
    m9t05u_02_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_43 :
    m9t05u_02_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_44 :
    m9t05u_02_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_45 :
    m9t05u_02_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_46 :
    m9t05u_02_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_47 :
    m9t05u_02_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_48 :
    m9t05u_02_evBoxOk 6 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_49 :
    m9t05u_02_evBoxOk 6 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_50 :
    m9t05u_02_evBoxOk 6 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_51 :
    m9t05u_02_evBoxOk 6 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_52 :
    m9t05u_02_evBoxOk 6 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_53 :
    m9t05u_02_evBoxOk 6 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_54 :
    m9t05u_02_evBoxOk 6 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_55 :
    m9t05u_02_evBoxOk 6 ⟨1025, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_56 :
    m9t05u_02_evBoxOk 6 ⟨1029, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_57 :
    m9t05u_02_evBoxOk 6 ⟨1033, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_58 :
    m9t05u_02_evBoxOk 6 ⟨1037, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_59 :
    m9t05u_02_evBoxOk 6 ⟨1041, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_60 :
    m9t05u_02_evBoxOk 6 ⟨1045, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_61 :
    m9t05u_02_evBoxOk 6 ⟨1049, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_62 :
    m9t05u_02_evBoxOk 6 ⟨1053, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_63 :
    m9t05u_02_evBoxOk 6 ⟨1057, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_64 :
    m9t05u_02_evBoxOk 6 ⟨1061, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_65 :
    m9t05u_02_evBoxOk 6 ⟨1065, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_66 :
    m9t05u_02_evBoxOk 6 ⟨1069, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_67 :
    m9t05u_02_evBoxOk 6 ⟨1073, 1077, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_68 :
    m9t05u_02_evBoxOk 6 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_69 :
    m9t05u_02_evBoxOk 6 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_70 :
    m9t05u_02_evBoxOk 6 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_71 :
    m9t05u_02_evBoxOk 6 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_72 :
    m9t05u_02_evBoxOk 6 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_73 :
    m9t05u_02_evBoxOk 6 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_74 :
    m9t05u_02_evBoxOk 6 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_75 :
    m9t05u_02_evBoxOk 6 ⟨1091, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_76 :
    m9t05u_02_evBoxOk 6 ⟨1093, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_77 :
    m9t05u_02_evBoxOk 6 ⟨1095, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_78 :
    m9t05u_02_evBoxOk 6 ⟨1097, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_79 :
    m9t05u_02_evBoxOk 6 ⟨1099, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_80 :
    m9t05u_02_evBoxOk 6 ⟨1101, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_81 :
    m9t05u_02_evBoxOk 6 ⟨1103, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_82 :
    m9t05u_02_evBoxOk 6 ⟨1105, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_83 :
    m9t05u_02_evBoxOk 6 ⟨1107, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_84 :
    m9t05u_02_evBoxOk 6 ⟨1109, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_85 :
    m9t05u_02_evBoxOk 6 ⟨1111, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_86 :
    m9t05u_02_evBoxOk 6 ⟨1113, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_87 :
    m9t05u_02_evBoxOk 6 ⟨1115, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_88 :
    m9t05u_02_evBoxOk 6 ⟨1117, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_89 :
    m9t05u_02_evBoxOk 6 ⟨1119, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_90 :
    m9t05u_02_evBoxOk 6 ⟨1121, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_91 :
    m9t05u_02_evBoxOk 6 ⟨1123, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_92 :
    m9t05u_02_evBoxOk 6 ⟨1125, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_93 :
    m9t05u_02_evBoxOk 6 ⟨1127, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_94 :
    m9t05u_02_evBoxOk 6 ⟨1129, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_95 :
    m9t05u_02_evBoxOk 6 ⟨1131, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_96 :
    m9t05u_02_evBoxOk 6 ⟨1133, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_97 :
    m9t05u_02_evBoxOk 6 ⟨1135, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_98 :
    m9t05u_02_evBoxOk 6 ⟨1137, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_99 :
    m9t05u_02_evBoxOk 6 ⟨1139, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_100 :
    m9t05u_02_evBoxOk 6 ⟨1141, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_101 :
    m9t05u_02_evBoxOk 6 ⟨1143, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_102 :
    m9t05u_02_evBoxOk 6 ⟨1145, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_103 :
    m9t05u_02_evBoxOk 6 ⟨1147, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_104 :
    m9t05u_02_evBoxOk 6 ⟨1149, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_105 :
    m9t05u_02_evBoxOk 6 ⟨1151, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_106 :
    m9t05u_02_evBoxOk 6 ⟨1153, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_107 :
    m9t05u_02_evBoxOk 6 ⟨1155, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_108 :
    m9t05u_02_evBoxOk 6 ⟨1157, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_109 :
    m9t05u_02_evBoxOk 6 ⟨1159, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_110 :
    m9t05u_02_evBoxOk 6 ⟨1161, 1165, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_111 :
    m9t05u_02_evBoxOk 6 ⟨1165, 1169, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_112 :
    m9t05u_02_evBoxOk 6 ⟨1169, 1173, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_113 :
    m9t05u_02_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_114 :
    m9t05u_02_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_115 :
    m9t05u_02_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_116 :
    m9t05u_02_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_117 :
    m9t05u_02_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_118 :
    m9t05u_02_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_119 :
    m9t05u_02_evBoxOk 6 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_120 :
    m9t05u_02_evBoxOk 6 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_121 :
    m9t05u_02_evBoxOk 6 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_122 :
    m9t05u_02_evBoxOk 6 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_123 :
    m9t05u_02_evBoxOk 6 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_124 :
    m9t05u_02_evBoxOk 6 ⟨1217, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_125 :
    m9t05u_02_evBoxOk 6 ⟨1221, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_126 :
    m9t05u_02_evBoxOk 6 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_127 :
    m9t05u_02_evBoxOk 6 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_128 :
    m9t05u_02_evBoxOk 6 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_129 :
    m9t05u_02_evBoxOk 6 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_130 :
    m9t05u_02_evBoxOk 6 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_131 :
    m9t05u_02_evBoxOk 6 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_132 :
    m9t05u_02_evBoxOk 6 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_133 :
    m9t05u_02_evBoxOk 6 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_134 :
    m9t05u_02_evBoxOk 6 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_135 :
    m9t05u_02_evBoxOk 6 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_136 :
    m9t05u_02_evBoxOk 6 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_137 :
    m9t05u_02_evBoxOk 6 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_138 :
    m9t05u_02_evBoxOk 6 ⟨1273, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_139 :
    m9t05u_02_evBoxOk 6 ⟨1277, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_140 :
    m9t05u_02_evBoxOk 6 ⟨1281, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_141 :
    m9t05u_02_evBoxOk 6 ⟨1285, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_142 :
    m9t05u_02_evBoxOk 6 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_143 :
    m9t05u_02_evBoxOk 6 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_144 :
    m9t05u_02_evBoxOk 6 ⟨1297, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_145 :
    m9t05u_02_evBoxOk 6 ⟨1301, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_146 :
    m9t05u_02_evBoxOk 6 ⟨1305, 1309, 128, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_147 :
    m9t05u_02_evBoxOk 6 ⟨1309, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_148 :
    m9t05u_02_evBoxOk 6 ⟨1311, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_149 :
    m9t05u_02_evBoxOk 6 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_150 :
    m9t05u_02_evBoxOk 6 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_151 :
    m9t05u_02_evBoxOk 6 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_152 :
    m9t05u_02_evBoxOk 6 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_153 :
    m9t05u_02_evBoxOk 6 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_154 :
    m9t05u_02_evBoxOk 6 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_155 :
    m9t05u_02_evBoxOk 6 ⟨1325, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_156 :
    m9t05u_02_evBoxOk 6 ⟨1327, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_157 :
    m9t05u_02_evBoxOk 6 ⟨1329, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_158 :
    m9t05u_02_evBoxOk 6 ⟨1331, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_159 :
    m9t05u_02_evBoxOk 6 ⟨1333, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_160 :
    m9t05u_02_evBoxOk 6 ⟨1335, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_161 :
    m9t05u_02_evBoxOk 6 ⟨1337, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_162 :
    m9t05u_02_evBoxOk 6 ⟨1339, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_163 :
    m9t05u_02_evBoxOk 6 ⟨1341, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_164 :
    m9t05u_02_evBoxOk 6 ⟨1343, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_165 :
    m9t05u_02_evBoxOk 6 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_166 :
    m9t05u_02_evBoxOk 6 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_167 :
    m9t05u_02_evBoxOk 6 ⟨1349, 1351, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_168 :
    m9t05u_02_evBoxOk 6 ⟨1351, 1352, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_169 :
    m9t05u_02_evBoxOk 6 ⟨1352, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_170 :
    m9t05u_02_evBoxOk 6 ⟨1353, 1354, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_171 :
    m9t05u_02_evBoxOk 6 ⟨1354, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_172 :
    m9t05u_02_evBoxOk 6 ⟨1355, 1356, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_173 :
    m9t05u_02_evBoxOk 6 ⟨1356, 1357, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_174 :
    m9t05u_02_evBoxOk 6 ⟨1357, 1358, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_175 :
    m9t05u_02_evBoxOk 6 ⟨1358, 1359, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_176 :
    m9t05u_02_evBoxOk 6 ⟨1359, 1360, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_177 :
    m9t05u_02_evBoxOk 6 ⟨1360, 1361, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_178 :
    m9t05u_02_evBoxOk 6 ⟨1361, 1362, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_179 :
    m9t05u_02_evBoxOk 6 ⟨1362, 1363, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_180 :
    m9t05u_02_evBoxOk 6 ⟨1363, 1364, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_181 :
    m9t05u_02_evBoxOk 6 ⟨1364, 1365, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_182 :
    m9t05u_02_evBoxOk 6 ⟨1365, 1366, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_183 :
    m9t05u_02_evBoxOk 6 ⟨1366, 1367, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_184 :
    m9t05u_02_evBoxOk 6 ⟨1367, 1368, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_185 :
    m9t05u_02_evBoxOk 6 ⟨1368, 1369, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_186 :
    m9t05u_02_evBoxOk 6 ⟨1369, 1370, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_187 :
    m9t05u_02_evBoxOk 6 ⟨1370, 1371, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_188 :
    m9t05u_02_evBoxOk 6 ⟨1371, 1372, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_189 :
    m9t05u_02_evBoxOk 6 ⟨1372, 1373, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_190 :
    m9t05u_02_evBoxOk 6 ⟨1373, 1374, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_191 :
    m9t05u_02_evBoxOk 6 ⟨1374, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_192 :
    m9t05u_02_evBoxOk 6 ⟨1375, 1376, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_193 :
    m9t05u_02_evBoxOk 6 ⟨1376, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_194 :
    m9t05u_02_evBoxOk 6 ⟨1377, 1379, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_195 :
    m9t05u_02_evBoxOk 6 ⟨1379, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_196 :
    m9t05u_02_evBoxOk 6 ⟨1381, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_197 :
    m9t05u_02_evBoxOk 6 ⟨1383, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_198 :
    m9t05u_02_evBoxOk 6 ⟨1385, 1387, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_199 :
    m9t05u_02_evBoxOk 6 ⟨1387, 1389, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_200 :
    m9t05u_02_evBoxOk 6 ⟨1389, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_201 :
    m9t05u_02_evBoxOk 6 ⟨1391, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_202 :
    m9t05u_02_evBoxOk 6 ⟨1393, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_203 :
    m9t05u_02_evBoxOk 6 ⟨1395, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_204 :
    m9t05u_02_evBoxOk 6 ⟨1397, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_205 :
    m9t05u_02_evBoxOk 6 ⟨1399, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_206 :
    m9t05u_02_evBoxOk 6 ⟨1401, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_207 :
    m9t05u_02_evBoxOk 6 ⟨1403, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_208 :
    m9t05u_02_evBoxOk 6 ⟨1405, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_209 :
    m9t05u_02_evBoxOk 6 ⟨1407, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_210 :
    m9t05u_02_evBoxOk 6 ⟨1409, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_211 :
    m9t05u_02_evBoxOk 6 ⟨1411, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_212 :
    m9t05u_02_evBoxOk 6 ⟨1413, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_213 :
    m9t05u_02_evBoxOk 6 ⟨1415, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_214 :
    m9t05u_02_evBoxOk 6 ⟨1417, 1421, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_215 :
    m9t05u_02_evBoxOk 6 ⟨1421, 1425, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_216 :
    m9t05u_02_evBoxOk 6 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_217 :
    m9t05u_02_evBoxOk 6 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_218 :
    m9t05u_02_evBoxOk 6 ⟨1433, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_219 :
    m9t05u_02_evBoxOk 6 ⟨1437, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_220 :
    m9t05u_02_evBoxOk 6 ⟨1441, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_221 :
    m9t05u_02_evBoxOk 6 ⟨1445, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_222 :
    m9t05u_02_evBoxOk 6 ⟨1449, 1453, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_223 :
    m9t05u_02_evBoxOk 6 ⟨1453, 1457, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_224 :
    m9t05u_02_evBoxOk 6 ⟨1457, 1461, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_225 :
    m9t05u_02_evBoxOk 6 ⟨1461, 1465, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_226 :
    m9t05u_02_evBoxOk 6 ⟨1465, 1469, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_227 :
    m9t05u_02_evBoxOk 6 ⟨1469, 1473, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_228 :
    m9t05u_02_evBoxOk 6 ⟨1473, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_229 :
    m9t05u_02_evBoxOk 6 ⟨1477, 1481, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_230 :
    m9t05u_02_evBoxOk 6 ⟨1481, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_231 :
    m9t05u_02_evBoxOk 6 ⟨1485, 1489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_232 :
    m9t05u_02_evBoxOk 6 ⟨1489, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_233 :
    m9t05u_02_evBoxOk 6 ⟨1493, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_234 :
    m9t05u_02_evBoxOk 6 ⟨1497, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_235 :
    m9t05u_02_evBoxOk 6 ⟨1501, 1509, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_236 :
    m9t05u_02_evBoxOk 6 ⟨1509, 1517, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_237 :
    m9t05u_02_evBoxOk 6 ⟨1517, 1525, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_238 :
    m9t05u_02_evBoxOk 6 ⟨1525, 1533, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_239 :
    m9t05u_02_evBoxOk 6 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_240 :
    m9t05u_02_evBoxOk 6 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_241 :
    m9t05u_02_evBoxOk 6 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_242 :
    m9t05u_02_evBoxOk 6 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_243 :
    m9t05u_02_evBoxOk 6 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_244 :
    m9t05u_02_evBoxOk 6 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_245 :
    m9t05u_02_evBoxOk 6 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_246 :
    m9t05u_02_evBoxOk 6 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_247 :
    m9t05u_02_evBoxOk 6 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_248 :
    m9t05u_02_evBoxOk 6 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_249 :
    m9t05u_02_evBoxOk 6 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_250 :
    m9t05u_02_evBoxOk 6 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_251 :
    m9t05u_02_evBoxOk 6 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_252 :
    m9t05u_02_evBoxOk 6 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_253 :
    m9t05u_02_evBoxOk 6 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_254 :
    m9t05u_02_evBoxOk 6 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_255 :
    m9t05u_02_evBoxOk 6 ⟨1661, 1677, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_256 :
    m9t05u_02_evBoxOk 6 ⟨1677, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_257 :
    m9t05u_02_evBoxOk 6 ⟨1693, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_258 :
    m9t05u_02_evBoxOk 6 ⟨1709, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_259 :
    m9t05u_02_evBoxOk 6 ⟨1725, 1741, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_260 :
    m9t05u_02_evBoxOk 6 ⟨1741, 1757, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_261 :
    m9t05u_02_evBoxOk 6 ⟨1757, 1773, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_262 :
    m9t05u_02_evBoxOk 6 ⟨1773, 1789, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_263 :
    m9t05u_02_evBoxOk 6 ⟨1789, 1805, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_264 :
    m9t05u_02_evBoxOk 6 ⟨1805, 1821, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_265 :
    m9t05u_02_evBoxOk 6 ⟨1821, 1837, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_266 :
    m9t05u_02_evBoxOk 6 ⟨1837, 1853, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_267 :
    m9t05u_02_evBoxOk 6 ⟨1853, 1869, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_268 :
    m9t05u_02_evBoxOk 6 ⟨1869, 1885, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_269 :
    m9t05u_02_evBoxOk 6 ⟨1885, 1901, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_270 :
    m9t05u_02_evBoxOk 6 ⟨1901, 1917, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_271 :
    m9t05u_02_evBoxOk 6 ⟨1917, 1933, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_272 :
    m9t05u_02_evBoxOk 6 ⟨1933, 1949, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_273 :
    m9t05u_02_evBoxOk 6 ⟨1949, 1981, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_274 :
    m9t05u_02_evBoxOk 6 ⟨1981, 2013, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_275 :
    m9t05u_02_evBoxOk 6 ⟨2013, 2045, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_276 :
    m9t05u_02_evBoxOk 6 ⟨2045, 2077, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_277 :
    m9t05u_02_evBoxOk 6 ⟨2077, 2109, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_278 :
    m9t05u_02_evBoxOk 6 ⟨2109, 2141, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_279 :
    m9t05u_02_evBoxOk 6 ⟨2141, 2173, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_280 :
    m9t05u_02_evBoxOk 6 ⟨2173, 2205, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_281 :
    m9t05u_02_evBoxOk 6 ⟨2205, 2237, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_282 :
    m9t05u_02_evBoxOk 6 ⟨2237, 2269, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_283 :
    m9t05u_02_evBoxOk 6 ⟨2269, 2301, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_284 :
    m9t05u_02_evBoxOk 6 ⟨2301, 2333, 128, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_285 :
    m9t05u_02_evBoxOk 6 ⟨2333, 2365, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_286 :
    m9t05u_02_evBoxOk 6 ⟨2365, 2397, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_287 :
    m9t05u_02_evBoxOk 6 ⟨2397, 2429, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_288 :
    m9t05u_02_evBoxOk 6 ⟨2429, 2493, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_289 :
    m9t05u_02_evBoxOk 6 ⟨2493, 2557, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_290 :
    m9t05u_02_evBoxOk 6 ⟨2557, 2621, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_291 :
    m9t05u_02_evBoxOk 6 ⟨2621, 2685, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_292 :
    m9t05u_02_evBoxOk 6 ⟨2685, 2749, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_293 :
    m9t05u_02_evBoxOk 6 ⟨2749, 2813, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_294 :
    m9t05u_02_evBoxOk 6 ⟨2813, 2877, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_295 :
    m9t05u_02_evBoxOk 6 ⟨2877, 2941, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_296 :
    m9t05u_02_evBoxOk 6 ⟨2941, 3005, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_297 :
    m9t05u_02_evBoxOk 6 ⟨3005, 3069, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_298 :
    m9t05u_02_evBoxOk 6 ⟨3069, 3133, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_299 :
    m9t05u_02_evBoxOk 6 ⟨3133, 3197, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_300 :
    m9t05u_02_evBoxOk 6 ⟨3197, 3261, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_301 :
    m9t05u_02_evBoxOk 6 ⟨3261, 3325, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_302 :
    m9t05u_02_evBoxOk 6 ⟨3325, 3453, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_303 :
    m9t05u_02_evBoxOk 6 ⟨3453, 3581, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_304 :
    m9t05u_02_evBoxOk 6 ⟨3581, 3709, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_305 :
    m9t05u_02_evBoxOk 6 ⟨3709, 3837, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_306 :
    m9t05u_02_evBoxOk 6 ⟨3837, 3965, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_307 :
    m9t05u_02_evBoxOk 6 ⟨3965, 4093, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_308 :
    m9t05u_02_evBoxOk 6 ⟨4093, 4221, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_309 :
    m9t05u_02_evBoxOk 6 ⟨4221, 4349, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_310 :
    m9t05u_02_evBoxOk 6 ⟨4349, 4477, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_311 :
    m9t05u_02_evBoxOk 6 ⟨4477, 4605, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_312 :
    m9t05u_02_evBoxOk 6 ⟨4605, 4733, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_313 :
    m9t05u_02_evBoxOk 6 ⟨4733, 4861, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_314 :
    m9t05u_02_evBoxOk 6 ⟨4861, 4989, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_315 :
    m9t05u_02_evBoxOk 6 ⟨4989, 5117, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_316 :
    m9t05u_02_evBoxOk 6 ⟨5117, 5245, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_317 :
    m9t05u_02_evBoxOk 6 ⟨5245, 5373, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_318 :
    m9t05u_02_evBoxOk 6 ⟨5373, 5501, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_319 :
    m9t05u_02_evBoxOk 6 ⟨5501, 5757, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_320 :
    m9t05u_02_evBoxOk 6 ⟨11514, 11901, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_321 :
    m9t05u_02_evBoxOk 6 ⟨11901, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m9t05u_02_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1045 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      7 1 (m9t05u_02_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_59 <|
  hr
private theorem m9t05u_02_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1201 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1045 128 (m9t05u_02_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_119 <|
  hr
private theorem m9t05u_02_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1363 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1201 128 (m9t05u_02_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_179 <|
  hr
private theorem m9t05u_02_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1541 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1363 128 (m9t05u_02_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_239 <|
  hr
private theorem m9t05u_02_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      3197 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      1541 128 (m9t05u_02_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_299 <|
  hr
private theorem m9t05u_02_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      3197 128 m9t05u_02_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m9t05u_02_ev6_321 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m9t05u_02_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t05u_02_m11 m9t05u_02_m12 m9t05u_02_m22
      m9t05u_02_m11Col m9t05u_02_m12Col m9t05u_02_m22Col
      m9t05u_02_hsI m9t05u_02_hσI m9t05u_02_heI
      6 48 1
      7 1 m9t05u_02_ev6_boxes = true :=
  m9t05u_02_ev6_ok_s0 <|
  m9t05u_02_ev6_ok_s1 <|
  m9t05u_02_ev6_ok_s2 <|
  m9t05u_02_ev6_ok_s3 <|
  m9t05u_02_ev6_ok_s4 <|
  m9t05u_02_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
