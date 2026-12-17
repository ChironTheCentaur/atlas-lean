/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Even Chunk 3 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_ev6_0 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1792, 1793, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_1 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1793, 1794, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_2 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1794, 1795, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_3 :
    b6r1_02bbabaa_evBoxOk 6 ⟨3590, 3591, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_4 :
    b6r1_02bbabaa_evBoxOk 6 ⟨3591, 3592, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_5 :
    b6r1_02bbabaa_evBoxOk 6 ⟨3592, 3593, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_6 :
    b6r1_02bbabaa_evBoxOk 6 ⟨3593, 3594, 512, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_7 :
    b6r1_02bbabaa_evBoxOk 6 ⟨3594, 3595, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_8 :
    b6r1_02bbabaa_evBoxOk 6 ⟨3595, 3596, 512, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_9 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1798, 1799, 256, 25, 8, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_10 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1799, 1800, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_11 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1800, 1801, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_12 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1801, 1802, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_13 :
    b6r1_02bbabaa_evBoxOk 6 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_14 :
    b6r1_02bbabaa_evBoxOk 6 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_15 :
    b6r1_02bbabaa_evBoxOk 6 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_16 :
    b6r1_02bbabaa_evBoxOk 6 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_17 :
    b6r1_02bbabaa_evBoxOk 6 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_18 :
    b6r1_02bbabaa_evBoxOk 6 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_19 :
    b6r1_02bbabaa_evBoxOk 6 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_20 :
    b6r1_02bbabaa_evBoxOk 6 ⟨911, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_21 :
    b6r1_02bbabaa_evBoxOk 6 ⟨913, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_22 :
    b6r1_02bbabaa_evBoxOk 6 ⟨915, 917, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_23 :
    b6r1_02bbabaa_evBoxOk 6 ⟨917, 919, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_24 :
    b6r1_02bbabaa_evBoxOk 6 ⟨919, 921, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_25 :
    b6r1_02bbabaa_evBoxOk 6 ⟨921, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_26 :
    b6r1_02bbabaa_evBoxOk 6 ⟨925, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_27 :
    b6r1_02bbabaa_evBoxOk 6 ⟨929, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_28 :
    b6r1_02bbabaa_evBoxOk 6 ⟨933, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_29 :
    b6r1_02bbabaa_evBoxOk 6 ⟨937, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_30 :
    b6r1_02bbabaa_evBoxOk 6 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_31 :
    b6r1_02bbabaa_evBoxOk 6 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_32 :
    b6r1_02bbabaa_evBoxOk 6 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_33 :
    b6r1_02bbabaa_evBoxOk 6 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_34 :
    b6r1_02bbabaa_evBoxOk 6 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_35 :
    b6r1_02bbabaa_evBoxOk 6 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_36 :
    b6r1_02bbabaa_evBoxOk 6 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_37 :
    b6r1_02bbabaa_evBoxOk 6 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_38 :
    b6r1_02bbabaa_evBoxOk 6 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_39 :
    b6r1_02bbabaa_evBoxOk 6 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_40 :
    b6r1_02bbabaa_evBoxOk 6 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_41 :
    b6r1_02bbabaa_evBoxOk 6 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_42 :
    b6r1_02bbabaa_evBoxOk 6 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_43 :
    b6r1_02bbabaa_evBoxOk 6 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_44 :
    b6r1_02bbabaa_evBoxOk 6 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_45 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_46 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_47 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_48 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_49 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_50 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_51 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1025, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_52 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1029, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_53 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1033, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_54 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1037, 1041, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_55 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_56 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_57 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_58 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_59 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_60 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_61 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_62 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_63 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1057, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_64 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1059, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_65 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1061, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_66 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1063, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_67 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1065, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_68 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1067, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_69 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1069, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_70 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1071, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_71 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1073, 1075, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_72 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1075, 1077, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_73 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1077, 1078, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_74 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1078, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_75 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1079, 1080, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_76 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1080, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_77 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1081, 1082, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_78 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1082, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_79 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1083, 1084, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_80 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1084, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_81 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1085, 1086, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_82 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1086, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_83 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1087, 1088, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_84 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1088, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_85 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1089, 1090, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_86 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1090, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_87 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1091, 1093, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_88 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1093, 1095, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_89 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1095, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_90 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1097, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_91 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1099, 1101, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_92 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1101, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_93 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1103, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_94 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1105, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_95 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1107, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_96 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1109, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_97 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1111, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_98 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1113, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_99 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1115, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_100 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1117, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_101 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1119, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_102 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1121, 1125, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_103 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1125, 1129, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_104 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_105 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_106 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_107 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_108 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_109 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_110 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_111 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_112 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_113 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_114 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_115 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_116 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_117 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_118 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_119 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_120 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_121 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_122 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1201, 1205, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_123 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1205, 1209, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_124 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1209, 1213, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_125 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1213, 1217, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_126 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1217, 1221, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_127 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1221, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_128 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_129 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_130 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_131 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_132 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_133 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_134 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_135 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_136 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_137 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_138 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_139 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_140 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1273, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_141 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1277, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_142 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_143 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_144 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_145 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_146 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_147 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_148 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_149 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_150 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_151 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1299, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_152 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1301, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_153 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1303, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_154 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1305, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_155 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_156 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_157 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1311, 1313, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_158 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1313, 1314, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_159 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1314, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_160 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1315, 1316, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_161 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1316, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_162 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1317, 1318, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_163 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1318, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_164 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1319, 1320, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_165 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1320, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_166 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1321, 1322, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_167 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1322, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_168 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1323, 1324, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_169 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1324, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_170 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1325, 1326, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_171 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1326, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_172 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1327, 1328, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_173 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1328, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_174 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1329, 1330, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_175 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1330, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_176 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1331, 1332, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_177 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1332, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_178 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1333, 1334, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_179 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1334, 1335, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_180 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1335, 1336, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_181 :
    b6r1_02bbabaa_evBoxOk 6 ⟨668, 669, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_182 :
    b6r1_02bbabaa_evBoxOk 6 ⟨669, 670, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_183 :
    b6r1_02bbabaa_evBoxOk 6 ⟨670, 671, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_184 :
    b6r1_02bbabaa_evBoxOk 6 ⟨671, 672, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_185 :
    b6r1_02bbabaa_evBoxOk 6 ⟨672, 673, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_186 :
    b6r1_02bbabaa_evBoxOk 6 ⟨673, 674, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_187 :
    b6r1_02bbabaa_evBoxOk 6 ⟨674, 675, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_188 :
    b6r1_02bbabaa_evBoxOk 6 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_189 :
    b6r1_02bbabaa_evBoxOk 6 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_190 :
    b6r1_02bbabaa_evBoxOk 6 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_191 :
    b6r1_02bbabaa_evBoxOk 6 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_192 :
    b6r1_02bbabaa_evBoxOk 6 ⟨679, 680, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_193 :
    b6r1_02bbabaa_evBoxOk 6 ⟨680, 681, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_194 :
    b6r1_02bbabaa_evBoxOk 6 ⟨681, 682, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_195 :
    b6r1_02bbabaa_evBoxOk 6 ⟨682, 683, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_196 :
    b6r1_02bbabaa_evBoxOk 6 ⟨683, 684, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_197 :
    b6r1_02bbabaa_evBoxOk 6 ⟨684, 685, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_198 :
    b6r1_02bbabaa_evBoxOk 6 ⟨685, 686, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_199 :
    b6r1_02bbabaa_evBoxOk 6 ⟨686, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_200 :
    b6r1_02bbabaa_evBoxOk 6 ⟨687, 689, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_201 :
    b6r1_02bbabaa_evBoxOk 6 ⟨689, 691, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_202 :
    b6r1_02bbabaa_evBoxOk 6 ⟨691, 693, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_203 :
    b6r1_02bbabaa_evBoxOk 6 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_204 :
    b6r1_02bbabaa_evBoxOk 6 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_205 :
    b6r1_02bbabaa_evBoxOk 6 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_206 :
    b6r1_02bbabaa_evBoxOk 6 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_207 :
    b6r1_02bbabaa_evBoxOk 6 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_208 :
    b6r1_02bbabaa_evBoxOk 6 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_209 :
    b6r1_02bbabaa_evBoxOk 6 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_210 :
    b6r1_02bbabaa_evBoxOk 6 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_211 :
    b6r1_02bbabaa_evBoxOk 6 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_212 :
    b6r1_02bbabaa_evBoxOk 6 ⟨711, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_213 :
    b6r1_02bbabaa_evBoxOk 6 ⟨713, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_214 :
    b6r1_02bbabaa_evBoxOk 6 ⟨715, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_215 :
    b6r1_02bbabaa_evBoxOk 6 ⟨717, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_216 :
    b6r1_02bbabaa_evBoxOk 6 ⟨719, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_217 :
    b6r1_02bbabaa_evBoxOk 6 ⟨721, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_218 :
    b6r1_02bbabaa_evBoxOk 6 ⟨723, 725, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_219 :
    b6r1_02bbabaa_evBoxOk 6 ⟨725, 727, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_220 :
    b6r1_02bbabaa_evBoxOk 6 ⟨727, 729, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_221 :
    b6r1_02bbabaa_evBoxOk 6 ⟨729, 731, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_222 :
    b6r1_02bbabaa_evBoxOk 6 ⟨731, 733, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_223 :
    b6r1_02bbabaa_evBoxOk 6 ⟨733, 735, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_224 :
    b6r1_02bbabaa_evBoxOk 6 ⟨735, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_225 :
    b6r1_02bbabaa_evBoxOk 6 ⟨737, 739, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_226 :
    b6r1_02bbabaa_evBoxOk 6 ⟨739, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_227 :
    b6r1_02bbabaa_evBoxOk 6 ⟨741, 743, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_228 :
    b6r1_02bbabaa_evBoxOk 6 ⟨743, 745, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_229 :
    b6r1_02bbabaa_evBoxOk 6 ⟨745, 747, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_230 :
    b6r1_02bbabaa_evBoxOk 6 ⟨747, 749, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_231 :
    b6r1_02bbabaa_evBoxOk 6 ⟨749, 751, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_232 :
    b6r1_02bbabaa_evBoxOk 6 ⟨751, 753, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_233 :
    b6r1_02bbabaa_evBoxOk 6 ⟨753, 755, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_234 :
    b6r1_02bbabaa_evBoxOk 6 ⟨755, 757, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_235 :
    b6r1_02bbabaa_evBoxOk 6 ⟨757, 759, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_236 :
    b6r1_02bbabaa_evBoxOk 6 ⟨759, 761, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_237 :
    b6r1_02bbabaa_evBoxOk 6 ⟨761, 763, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_238 :
    b6r1_02bbabaa_evBoxOk 6 ⟨763, 765, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_239 :
    b6r1_02bbabaa_evBoxOk 6 ⟨765, 767, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_240 :
    b6r1_02bbabaa_evBoxOk 6 ⟨767, 769, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_241 :
    b6r1_02bbabaa_evBoxOk 6 ⟨769, 771, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_242 :
    b6r1_02bbabaa_evBoxOk 6 ⟨771, 773, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_243 :
    b6r1_02bbabaa_evBoxOk 6 ⟨773, 775, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_244 :
    b6r1_02bbabaa_evBoxOk 6 ⟨775, 777, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_245 :
    b6r1_02bbabaa_evBoxOk 6 ⟨777, 779, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_246 :
    b6r1_02bbabaa_evBoxOk 6 ⟨779, 781, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_247 :
    b6r1_02bbabaa_evBoxOk 6 ⟨781, 783, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_248 :
    b6r1_02bbabaa_evBoxOk 6 ⟨783, 785, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_249 :
    b6r1_02bbabaa_evBoxOk 6 ⟨785, 787, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_250 :
    b6r1_02bbabaa_evBoxOk 6 ⟨787, 789, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_251 :
    b6r1_02bbabaa_evBoxOk 6 ⟨789, 791, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_252 :
    b6r1_02bbabaa_evBoxOk 6 ⟨791, 793, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_253 :
    b6r1_02bbabaa_evBoxOk 6 ⟨793, 795, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_254 :
    b6r1_02bbabaa_evBoxOk 6 ⟨795, 797, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_255 :
    b6r1_02bbabaa_evBoxOk 6 ⟨797, 799, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_256 :
    b6r1_02bbabaa_evBoxOk 6 ⟨799, 801, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_257 :
    b6r1_02bbabaa_evBoxOk 6 ⟨801, 803, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_258 :
    b6r1_02bbabaa_evBoxOk 6 ⟨803, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_259 :
    b6r1_02bbabaa_evBoxOk 6 ⟨805, 807, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_260 :
    b6r1_02bbabaa_evBoxOk 6 ⟨807, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_261 :
    b6r1_02bbabaa_evBoxOk 6 ⟨809, 813, 64, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_262 :
    b6r1_02bbabaa_evBoxOk 6 ⟨813, 817, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_263 :
    b6r1_02bbabaa_evBoxOk 6 ⟨817, 821, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_264 :
    b6r1_02bbabaa_evBoxOk 6 ⟨821, 825, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_265 :
    b6r1_02bbabaa_evBoxOk 6 ⟨825, 829, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_266 :
    b6r1_02bbabaa_evBoxOk 6 ⟨829, 833, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_267 :
    b6r1_02bbabaa_evBoxOk 6 ⟨833, 837, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_268 :
    b6r1_02bbabaa_evBoxOk 6 ⟨837, 841, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_269 :
    b6r1_02bbabaa_evBoxOk 6 ⟨841, 845, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_270 :
    b6r1_02bbabaa_evBoxOk 6 ⟨845, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_271 :
    b6r1_02bbabaa_evBoxOk 6 ⟨849, 853, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_272 :
    b6r1_02bbabaa_evBoxOk 6 ⟨853, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_273 :
    b6r1_02bbabaa_evBoxOk 6 ⟨857, 861, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_274 :
    b6r1_02bbabaa_evBoxOk 6 ⟨861, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_275 :
    b6r1_02bbabaa_evBoxOk 6 ⟨865, 869, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_276 :
    b6r1_02bbabaa_evBoxOk 6 ⟨869, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_277 :
    b6r1_02bbabaa_evBoxOk 6 ⟨873, 877, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_278 :
    b6r1_02bbabaa_evBoxOk 6 ⟨877, 881, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_279 :
    b6r1_02bbabaa_evBoxOk 6 ⟨881, 889, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_280 :
    b6r1_02bbabaa_evBoxOk 6 ⟨889, 897, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_281 :
    b6r1_02bbabaa_evBoxOk 6 ⟨897, 905, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_282 :
    b6r1_02bbabaa_evBoxOk 6 ⟨905, 913, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_283 :
    b6r1_02bbabaa_evBoxOk 6 ⟨913, 921, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_284 :
    b6r1_02bbabaa_evBoxOk 6 ⟨921, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_285 :
    b6r1_02bbabaa_evBoxOk 6 ⟨929, 937, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_286 :
    b6r1_02bbabaa_evBoxOk 6 ⟨937, 945, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_287 :
    b6r1_02bbabaa_evBoxOk 6 ⟨945, 953, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_288 :
    b6r1_02bbabaa_evBoxOk 6 ⟨953, 961, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_289 :
    b6r1_02bbabaa_evBoxOk 6 ⟨961, 969, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_290 :
    b6r1_02bbabaa_evBoxOk 6 ⟨969, 977, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_291 :
    b6r1_02bbabaa_evBoxOk 6 ⟨977, 985, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_292 :
    b6r1_02bbabaa_evBoxOk 6 ⟨985, 993, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_293 :
    b6r1_02bbabaa_evBoxOk 6 ⟨993, 1001, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_294 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1001, 1009, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_295 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1009, 1025, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_296 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1025, 1041, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_297 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1041, 1057, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_298 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1057, 1073, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_299 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1073, 1089, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_300 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1089, 1105, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_301 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1105, 1121, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_302 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1121, 1137, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_303 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1137, 1153, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_304 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1153, 1169, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_305 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1169, 1185, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_306 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1185, 1201, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_307 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1201, 1217, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_308 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1217, 1233, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_309 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1233, 1249, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_310 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1249, 1281, 64, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_311 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1281, 1313, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_312 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1313, 1345, 64, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_313 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1345, 1377, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_314 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1377, 1409, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_315 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1409, 1441, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_316 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1441, 1473, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_317 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1473, 1505, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_318 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1505, 1537, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_319 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1537, 1569, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_320 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1569, 1601, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_321 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1601, 1633, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_322 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1633, 1665, 64, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_323 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1665, 1697, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_324 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1697, 1729, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_325 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1729, 1761, 64, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_326 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1761, 1825, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_327 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1825, 1889, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_328 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1889, 1953, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_329 :
    b6r1_02bbabaa_evBoxOk 6 ⟨1953, 2017, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_330 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2017, 2081, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_331 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2081, 2145, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_332 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2145, 2209, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_333 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2209, 2273, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_334 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2273, 2337, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_335 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2337, 2401, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_336 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2401, 2465, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_337 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2465, 2529, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_338 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2529, 2593, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_339 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2593, 2657, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_340 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2657, 2721, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_341 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2721, 2785, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_342 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2785, 2849, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_343 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2849, 2977, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_344 :
    b6r1_02bbabaa_evBoxOk 6 ⟨2977, 3072, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1051 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      7 1 (b6r1_02bbabaa_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_59 <|
  hr
private theorem b6r1_02bbabaa_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1193 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1051 128 (b6r1_02bbabaa_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_119 <|
  hr
private theorem b6r1_02bbabaa_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1335 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1193 128 (b6r1_02bbabaa_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_179 <|
  hr
private theorem b6r1_02bbabaa_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      767 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1335 128 (b6r1_02bbabaa_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_239 <|
  hr
private theorem b6r1_02bbabaa_ev6_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1089 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      767 64 (b6r1_02bbabaa_ev6_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_299 <|
  hr
private theorem b6r1_02bbabaa_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      1089 64 b6r1_02bbabaa_ev6_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_ev6_344 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6r1_02bbabaa_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_m11 b6r1_02bbabaa_m12 b6r1_02bbabaa_m22
      b6r1_02bbabaa_m11Col b6r1_02bbabaa_m12Col b6r1_02bbabaa_m22Col
      b6r1_02bbabaa_hsI b6r1_02bbabaa_hσI b6r1_02bbabaa_heI
      6 48 1
      7 1 b6r1_02bbabaa_ev6_boxes = true :=
  b6r1_02bbabaa_ev6_ok_s0 <|
  b6r1_02bbabaa_ev6_ok_s1 <|
  b6r1_02bbabaa_ev6_ok_s2 <|
  b6r1_02bbabaa_ev6_ok_s3 <|
  b6r1_02bbabaa_ev6_ok_s4 <|
  b6r1_02bbabaa_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
