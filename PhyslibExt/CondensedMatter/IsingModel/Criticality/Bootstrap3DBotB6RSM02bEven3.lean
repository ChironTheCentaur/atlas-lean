/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02bCore

/-!
# Mixed Even Chunk 3 for `[0.517563,0.517625]x[1.3997,1.3999]` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `b6rsm_02b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02b_ev6_0 :
    b6rsm_02b_evBoxOk 6 ⟨1792, 1793, 256, 25, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_1 :
    b6rsm_02b_evBoxOk 6 ⟨1793, 1794, 256, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_2 :
    b6rsm_02b_evBoxOk 6 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_3 :
    b6rsm_02b_evBoxOk 6 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_4 :
    b6rsm_02b_evBoxOk 6 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_5 :
    b6rsm_02b_evBoxOk 6 ⟨900, 901, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_6 :
    b6rsm_02b_evBoxOk 6 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_7 :
    b6rsm_02b_evBoxOk 6 ⟨903, 905, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_8 :
    b6rsm_02b_evBoxOk 6 ⟨905, 907, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_9 :
    b6rsm_02b_evBoxOk 6 ⟨907, 909, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_10 :
    b6rsm_02b_evBoxOk 6 ⟨909, 911, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_11 :
    b6rsm_02b_evBoxOk 6 ⟨911, 913, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_12 :
    b6rsm_02b_evBoxOk 6 ⟨913, 915, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_13 :
    b6rsm_02b_evBoxOk 6 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_14 :
    b6rsm_02b_evBoxOk 6 ⟨919, 923, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_15 :
    b6rsm_02b_evBoxOk 6 ⟨923, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_16 :
    b6rsm_02b_evBoxOk 6 ⟨927, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_17 :
    b6rsm_02b_evBoxOk 6 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_18 :
    b6rsm_02b_evBoxOk 6 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_19 :
    b6rsm_02b_evBoxOk 6 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_20 :
    b6rsm_02b_evBoxOk 6 ⟨943, 947, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_21 :
    b6rsm_02b_evBoxOk 6 ⟨947, 951, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_22 :
    b6rsm_02b_evBoxOk 6 ⟨951, 955, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_23 :
    b6rsm_02b_evBoxOk 6 ⟨955, 959, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_24 :
    b6rsm_02b_evBoxOk 6 ⟨959, 963, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_25 :
    b6rsm_02b_evBoxOk 6 ⟨963, 967, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_26 :
    b6rsm_02b_evBoxOk 6 ⟨967, 971, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_27 :
    b6rsm_02b_evBoxOk 6 ⟨971, 975, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_28 :
    b6rsm_02b_evBoxOk 6 ⟨975, 979, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_29 :
    b6rsm_02b_evBoxOk 6 ⟨979, 983, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_30 :
    b6rsm_02b_evBoxOk 6 ⟨983, 987, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_31 :
    b6rsm_02b_evBoxOk 6 ⟨987, 991, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_32 :
    b6rsm_02b_evBoxOk 6 ⟨991, 995, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_33 :
    b6rsm_02b_evBoxOk 6 ⟨995, 999, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_34 :
    b6rsm_02b_evBoxOk 6 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_35 :
    b6rsm_02b_evBoxOk 6 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_36 :
    b6rsm_02b_evBoxOk 6 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_37 :
    b6rsm_02b_evBoxOk 6 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_38 :
    b6rsm_02b_evBoxOk 6 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_39 :
    b6rsm_02b_evBoxOk 6 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_40 :
    b6rsm_02b_evBoxOk 6 ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_41 :
    b6rsm_02b_evBoxOk 6 ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_42 :
    b6rsm_02b_evBoxOk 6 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_43 :
    b6rsm_02b_evBoxOk 6 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_44 :
    b6rsm_02b_evBoxOk 6 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_45 :
    b6rsm_02b_evBoxOk 6 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_46 :
    b6rsm_02b_evBoxOk 6 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_47 :
    b6rsm_02b_evBoxOk 6 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_48 :
    b6rsm_02b_evBoxOk 6 ⟨1055, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_49 :
    b6rsm_02b_evBoxOk 6 ⟨1059, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_50 :
    b6rsm_02b_evBoxOk 6 ⟨1063, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_51 :
    b6rsm_02b_evBoxOk 6 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_52 :
    b6rsm_02b_evBoxOk 6 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_53 :
    b6rsm_02b_evBoxOk 6 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_54 :
    b6rsm_02b_evBoxOk 6 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_55 :
    b6rsm_02b_evBoxOk 6 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_56 :
    b6rsm_02b_evBoxOk 6 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_57 :
    b6rsm_02b_evBoxOk 6 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_58 :
    b6rsm_02b_evBoxOk 6 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_59 :
    b6rsm_02b_evBoxOk 6 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_60 :
    b6rsm_02b_evBoxOk 6 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_61 :
    b6rsm_02b_evBoxOk 6 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_62 :
    b6rsm_02b_evBoxOk 6 ⟨1089, 1093, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_63 :
    b6rsm_02b_evBoxOk 6 ⟨1093, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_64 :
    b6rsm_02b_evBoxOk 6 ⟨1097, 1101, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_65 :
    b6rsm_02b_evBoxOk 6 ⟨1101, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_66 :
    b6rsm_02b_evBoxOk 6 ⟨1105, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_67 :
    b6rsm_02b_evBoxOk 6 ⟨1109, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_68 :
    b6rsm_02b_evBoxOk 6 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_69 :
    b6rsm_02b_evBoxOk 6 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_70 :
    b6rsm_02b_evBoxOk 6 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_71 :
    b6rsm_02b_evBoxOk 6 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_72 :
    b6rsm_02b_evBoxOk 6 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_73 :
    b6rsm_02b_evBoxOk 6 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_74 :
    b6rsm_02b_evBoxOk 6 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_75 :
    b6rsm_02b_evBoxOk 6 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_76 :
    b6rsm_02b_evBoxOk 6 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_77 :
    b6rsm_02b_evBoxOk 6 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_78 :
    b6rsm_02b_evBoxOk 6 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_79 :
    b6rsm_02b_evBoxOk 6 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_80 :
    b6rsm_02b_evBoxOk 6 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_81 :
    b6rsm_02b_evBoxOk 6 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_82 :
    b6rsm_02b_evBoxOk 6 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_83 :
    b6rsm_02b_evBoxOk 6 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_84 :
    b6rsm_02b_evBoxOk 6 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_85 :
    b6rsm_02b_evBoxOk 6 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_86 :
    b6rsm_02b_evBoxOk 6 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_87 :
    b6rsm_02b_evBoxOk 6 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_88 :
    b6rsm_02b_evBoxOk 6 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_89 :
    b6rsm_02b_evBoxOk 6 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_90 :
    b6rsm_02b_evBoxOk 6 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_91 :
    b6rsm_02b_evBoxOk 6 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_92 :
    b6rsm_02b_evBoxOk 6 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_93 :
    b6rsm_02b_evBoxOk 6 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_94 :
    b6rsm_02b_evBoxOk 6 ⟨1217, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_95 :
    b6rsm_02b_evBoxOk 6 ⟨1221, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_96 :
    b6rsm_02b_evBoxOk 6 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_97 :
    b6rsm_02b_evBoxOk 6 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_98 :
    b6rsm_02b_evBoxOk 6 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_99 :
    b6rsm_02b_evBoxOk 6 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_100 :
    b6rsm_02b_evBoxOk 6 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_101 :
    b6rsm_02b_evBoxOk 6 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_102 :
    b6rsm_02b_evBoxOk 6 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_103 :
    b6rsm_02b_evBoxOk 6 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_104 :
    b6rsm_02b_evBoxOk 6 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_105 :
    b6rsm_02b_evBoxOk 6 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_106 :
    b6rsm_02b_evBoxOk 6 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_107 :
    b6rsm_02b_evBoxOk 6 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_108 :
    b6rsm_02b_evBoxOk 6 ⟨1273, 1277, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_109 :
    b6rsm_02b_evBoxOk 6 ⟨1277, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_110 :
    b6rsm_02b_evBoxOk 6 ⟨1281, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_111 :
    b6rsm_02b_evBoxOk 6 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_112 :
    b6rsm_02b_evBoxOk 6 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_113 :
    b6rsm_02b_evBoxOk 6 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_114 :
    b6rsm_02b_evBoxOk 6 ⟨1291, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_115 :
    b6rsm_02b_evBoxOk 6 ⟨1293, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_116 :
    b6rsm_02b_evBoxOk 6 ⟨1295, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_117 :
    b6rsm_02b_evBoxOk 6 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_118 :
    b6rsm_02b_evBoxOk 6 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_119 :
    b6rsm_02b_evBoxOk 6 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_120 :
    b6rsm_02b_evBoxOk 6 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_121 :
    b6rsm_02b_evBoxOk 6 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_122 :
    b6rsm_02b_evBoxOk 6 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_123 :
    b6rsm_02b_evBoxOk 6 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_124 :
    b6rsm_02b_evBoxOk 6 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_125 :
    b6rsm_02b_evBoxOk 6 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_126 :
    b6rsm_02b_evBoxOk 6 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_127 :
    b6rsm_02b_evBoxOk 6 ⟨1317, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_128 :
    b6rsm_02b_evBoxOk 6 ⟨1319, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_129 :
    b6rsm_02b_evBoxOk 6 ⟨1321, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_130 :
    b6rsm_02b_evBoxOk 6 ⟨1323, 1325, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_131 :
    b6rsm_02b_evBoxOk 6 ⟨1325, 1327, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_132 :
    b6rsm_02b_evBoxOk 6 ⟨1327, 1329, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_133 :
    b6rsm_02b_evBoxOk 6 ⟨1329, 1330, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_134 :
    b6rsm_02b_evBoxOk 6 ⟨1330, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_135 :
    b6rsm_02b_evBoxOk 6 ⟨1331, 1332, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_136 :
    b6rsm_02b_evBoxOk 6 ⟨1332, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_137 :
    b6rsm_02b_evBoxOk 6 ⟨1333, 1334, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_138 :
    b6rsm_02b_evBoxOk 6 ⟨1334, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_139 :
    b6rsm_02b_evBoxOk 6 ⟨1335, 1337, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_140 :
    b6rsm_02b_evBoxOk 6 ⟨1337, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_141 :
    b6rsm_02b_evBoxOk 6 ⟨1339, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_142 :
    b6rsm_02b_evBoxOk 6 ⟨1341, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_143 :
    b6rsm_02b_evBoxOk 6 ⟨1343, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_144 :
    b6rsm_02b_evBoxOk 6 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_145 :
    b6rsm_02b_evBoxOk 6 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_146 :
    b6rsm_02b_evBoxOk 6 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_147 :
    b6rsm_02b_evBoxOk 6 ⟨1351, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_148 :
    b6rsm_02b_evBoxOk 6 ⟨1353, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_149 :
    b6rsm_02b_evBoxOk 6 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_150 :
    b6rsm_02b_evBoxOk 6 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_151 :
    b6rsm_02b_evBoxOk 6 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_152 :
    b6rsm_02b_evBoxOk 6 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_153 :
    b6rsm_02b_evBoxOk 6 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_154 :
    b6rsm_02b_evBoxOk 6 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_155 :
    b6rsm_02b_evBoxOk 6 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_156 :
    b6rsm_02b_evBoxOk 6 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_157 :
    b6rsm_02b_evBoxOk 6 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_158 :
    b6rsm_02b_evBoxOk 6 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_159 :
    b6rsm_02b_evBoxOk 6 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_160 :
    b6rsm_02b_evBoxOk 6 ⟨1377, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_161 :
    b6rsm_02b_evBoxOk 6 ⟨1381, 1385, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_162 :
    b6rsm_02b_evBoxOk 6 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_163 :
    b6rsm_02b_evBoxOk 6 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_164 :
    b6rsm_02b_evBoxOk 6 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_165 :
    b6rsm_02b_evBoxOk 6 ⟨1397, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_166 :
    b6rsm_02b_evBoxOk 6 ⟨1401, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_167 :
    b6rsm_02b_evBoxOk 6 ⟨1405, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_168 :
    b6rsm_02b_evBoxOk 6 ⟨1409, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_169 :
    b6rsm_02b_evBoxOk 6 ⟨1413, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_170 :
    b6rsm_02b_evBoxOk 6 ⟨1417, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_171 :
    b6rsm_02b_evBoxOk 6 ⟨1421, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_172 :
    b6rsm_02b_evBoxOk 6 ⟨1425, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_173 :
    b6rsm_02b_evBoxOk 6 ⟨1429, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_174 :
    b6rsm_02b_evBoxOk 6 ⟨1433, 1437, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_175 :
    b6rsm_02b_evBoxOk 6 ⟨1437, 1441, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_176 :
    b6rsm_02b_evBoxOk 6 ⟨1441, 1445, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_177 :
    b6rsm_02b_evBoxOk 6 ⟨1445, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_178 :
    b6rsm_02b_evBoxOk 6 ⟨1449, 1453, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_179 :
    b6rsm_02b_evBoxOk 6 ⟨1453, 1457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_180 :
    b6rsm_02b_evBoxOk 6 ⟨1457, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_181 :
    b6rsm_02b_evBoxOk 6 ⟨1461, 1469, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_182 :
    b6rsm_02b_evBoxOk 6 ⟨1469, 1477, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_183 :
    b6rsm_02b_evBoxOk 6 ⟨1477, 1485, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_184 :
    b6rsm_02b_evBoxOk 6 ⟨1485, 1493, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_185 :
    b6rsm_02b_evBoxOk 6 ⟨1493, 1501, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_186 :
    b6rsm_02b_evBoxOk 6 ⟨1501, 1509, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_187 :
    b6rsm_02b_evBoxOk 6 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_188 :
    b6rsm_02b_evBoxOk 6 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_189 :
    b6rsm_02b_evBoxOk 6 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_190 :
    b6rsm_02b_evBoxOk 6 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_191 :
    b6rsm_02b_evBoxOk 6 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_192 :
    b6rsm_02b_evBoxOk 6 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_193 :
    b6rsm_02b_evBoxOk 6 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_194 :
    b6rsm_02b_evBoxOk 6 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_195 :
    b6rsm_02b_evBoxOk 6 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_196 :
    b6rsm_02b_evBoxOk 6 ⟨1581, 1589, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_197 :
    b6rsm_02b_evBoxOk 6 ⟨1589, 1597, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_198 :
    b6rsm_02b_evBoxOk 6 ⟨1597, 1605, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_199 :
    b6rsm_02b_evBoxOk 6 ⟨1605, 1613, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_200 :
    b6rsm_02b_evBoxOk 6 ⟨1613, 1621, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_201 :
    b6rsm_02b_evBoxOk 6 ⟨1621, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_202 :
    b6rsm_02b_evBoxOk 6 ⟨1629, 1637, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_203 :
    b6rsm_02b_evBoxOk 6 ⟨1637, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_204 :
    b6rsm_02b_evBoxOk 6 ⟨1645, 1653, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_205 :
    b6rsm_02b_evBoxOk 6 ⟨1653, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_206 :
    b6rsm_02b_evBoxOk 6 ⟨1661, 1677, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_207 :
    b6rsm_02b_evBoxOk 6 ⟨1677, 1693, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_208 :
    b6rsm_02b_evBoxOk 6 ⟨1693, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_209 :
    b6rsm_02b_evBoxOk 6 ⟨1709, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_210 :
    b6rsm_02b_evBoxOk 6 ⟨1725, 1741, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_211 :
    b6rsm_02b_evBoxOk 6 ⟨1741, 1757, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_212 :
    b6rsm_02b_evBoxOk 6 ⟨1757, 1773, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_213 :
    b6rsm_02b_evBoxOk 6 ⟨1773, 1789, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_214 :
    b6rsm_02b_evBoxOk 6 ⟨1789, 1805, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_215 :
    b6rsm_02b_evBoxOk 6 ⟨1805, 1821, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_216 :
    b6rsm_02b_evBoxOk 6 ⟨1821, 1837, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_217 :
    b6rsm_02b_evBoxOk 6 ⟨1837, 1853, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_218 :
    b6rsm_02b_evBoxOk 6 ⟨1853, 1869, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_219 :
    b6rsm_02b_evBoxOk 6 ⟨1869, 1885, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_220 :
    b6rsm_02b_evBoxOk 6 ⟨1885, 1901, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_221 :
    b6rsm_02b_evBoxOk 6 ⟨1901, 1917, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_222 :
    b6rsm_02b_evBoxOk 6 ⟨1917, 1933, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_223 :
    b6rsm_02b_evBoxOk 6 ⟨1933, 1949, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_224 :
    b6rsm_02b_evBoxOk 6 ⟨1949, 1965, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_225 :
    b6rsm_02b_evBoxOk 6 ⟨1965, 1981, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_226 :
    b6rsm_02b_evBoxOk 6 ⟨1981, 1997, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_227 :
    b6rsm_02b_evBoxOk 6 ⟨1997, 2013, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_228 :
    b6rsm_02b_evBoxOk 6 ⟨2013, 2029, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_229 :
    b6rsm_02b_evBoxOk 6 ⟨2029, 2045, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_230 :
    b6rsm_02b_evBoxOk 6 ⟨2045, 2061, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_231 :
    b6rsm_02b_evBoxOk 6 ⟨2061, 2093, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_232 :
    b6rsm_02b_evBoxOk 6 ⟨2093, 2125, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_233 :
    b6rsm_02b_evBoxOk 6 ⟨2125, 2157, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_234 :
    b6rsm_02b_evBoxOk 6 ⟨2157, 2189, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_235 :
    b6rsm_02b_evBoxOk 6 ⟨2189, 2221, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_236 :
    b6rsm_02b_evBoxOk 6 ⟨2221, 2253, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_237 :
    b6rsm_02b_evBoxOk 6 ⟨2253, 2285, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_238 :
    b6rsm_02b_evBoxOk 6 ⟨2285, 2317, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_239 :
    b6rsm_02b_evBoxOk 6 ⟨2317, 2349, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_240 :
    b6rsm_02b_evBoxOk 6 ⟨2349, 2381, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_241 :
    b6rsm_02b_evBoxOk 6 ⟨2381, 2413, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_242 :
    b6rsm_02b_evBoxOk 6 ⟨2413, 2445, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_243 :
    b6rsm_02b_evBoxOk 6 ⟨2445, 2477, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_244 :
    b6rsm_02b_evBoxOk 6 ⟨2477, 2509, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_245 :
    b6rsm_02b_evBoxOk 6 ⟨2509, 2541, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_246 :
    b6rsm_02b_evBoxOk 6 ⟨2541, 2573, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_247 :
    b6rsm_02b_evBoxOk 6 ⟨2573, 2605, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_248 :
    b6rsm_02b_evBoxOk 6 ⟨2605, 2637, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_249 :
    b6rsm_02b_evBoxOk 6 ⟨2637, 2669, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_250 :
    b6rsm_02b_evBoxOk 6 ⟨2669, 2733, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_251 :
    b6rsm_02b_evBoxOk 6 ⟨2733, 2797, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_252 :
    b6rsm_02b_evBoxOk 6 ⟨2797, 2861, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_253 :
    b6rsm_02b_evBoxOk 6 ⟨2861, 2925, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_254 :
    b6rsm_02b_evBoxOk 6 ⟨2925, 2989, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_255 :
    b6rsm_02b_evBoxOk 6 ⟨2989, 3053, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_256 :
    b6rsm_02b_evBoxOk 6 ⟨3053, 3117, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_257 :
    b6rsm_02b_evBoxOk 6 ⟨3117, 3181, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_258 :
    b6rsm_02b_evBoxOk 6 ⟨3181, 3245, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_259 :
    b6rsm_02b_evBoxOk 6 ⟨3245, 3309, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_260 :
    b6rsm_02b_evBoxOk 6 ⟨3309, 3373, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_261 :
    b6rsm_02b_evBoxOk 6 ⟨3373, 3437, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_262 :
    b6rsm_02b_evBoxOk 6 ⟨3437, 3501, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_263 :
    b6rsm_02b_evBoxOk 6 ⟨3501, 3565, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_264 :
    b6rsm_02b_evBoxOk 6 ⟨3565, 3629, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_265 :
    b6rsm_02b_evBoxOk 6 ⟨3629, 3693, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_266 :
    b6rsm_02b_evBoxOk 6 ⟨3693, 3757, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_267 :
    b6rsm_02b_evBoxOk 6 ⟨3757, 3821, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_268 :
    b6rsm_02b_evBoxOk 6 ⟨3821, 3885, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_269 :
    b6rsm_02b_evBoxOk 6 ⟨3885, 4013, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_270 :
    b6rsm_02b_evBoxOk 6 ⟨4013, 4141, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_271 :
    b6rsm_02b_evBoxOk 6 ⟨4141, 4269, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_272 :
    b6rsm_02b_evBoxOk 6 ⟨4269, 4397, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_273 :
    b6rsm_02b_evBoxOk 6 ⟨4397, 4525, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_274 :
    b6rsm_02b_evBoxOk 6 ⟨4525, 4653, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_275 :
    b6rsm_02b_evBoxOk 6 ⟨4653, 4781, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_276 :
    b6rsm_02b_evBoxOk 6 ⟨4781, 4909, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_277 :
    b6rsm_02b_evBoxOk 6 ⟨4909, 5037, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_278 :
    b6rsm_02b_evBoxOk 6 ⟨5037, 5165, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_279 :
    b6rsm_02b_evBoxOk 6 ⟨5165, 5293, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_280 :
    b6rsm_02b_evBoxOk 6 ⟨5293, 5421, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_281 :
    b6rsm_02b_evBoxOk 6 ⟨5421, 5549, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_282 :
    b6rsm_02b_evBoxOk 6 ⟨5549, 5677, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_283 :
    b6rsm_02b_evBoxOk 6 ⟨5677, 5805, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_284 :
    b6rsm_02b_evBoxOk 6 ⟨5805, 5933, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_285 :
    b6rsm_02b_evBoxOk 6 ⟨5933, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b6rsm_02b_ev6_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      1085 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      7 1 (b6rsm_02b_ev6_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_59 <|
  hr
private theorem b6rsm_02b_ev6_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      1303 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      1085 128 (b6rsm_02b_ev6_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_119 <|
  hr
private theorem b6rsm_02b_ev6_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      1457 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      1303 128 (b6rsm_02b_ev6_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_179 <|
  hr
private theorem b6rsm_02b_ev6_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      2349 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      1457 128 (b6rsm_02b_ev6_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_239 <|
  hr
private theorem b6rsm_02b_ev6_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      2349 128 b6rsm_02b_ev6_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b6rsm_02b_ev6_285 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b6rsm_02b_ev6_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02b_m11 b6rsm_02b_m12 b6rsm_02b_m22
      b6rsm_02b_m11Col b6rsm_02b_m12Col b6rsm_02b_m22Col
      b6rsm_02b_hsI b6rsm_02b_hσI b6rsm_02b_heI
      6 48 1
      7 1 b6rsm_02b_ev6_boxes = true :=
  b6rsm_02b_ev6_ok_s0 <|
  b6rsm_02b_ev6_ok_s1 <|
  b6rsm_02b_ev6_ok_s2 <|
  b6rsm_02b_ev6_ok_s3 <|
  b6rsm_02b_ev6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
