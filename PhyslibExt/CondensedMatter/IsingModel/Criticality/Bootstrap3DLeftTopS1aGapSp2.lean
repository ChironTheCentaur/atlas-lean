/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapCore

/-!
# Single Spin Chunk 2 for `[0.5005, 0.501125] (Δ_ε ≥ 1.0897)` (`P46-C2b-7`)

Even spins `ℓ ∈ [6..6]` for `ltS1aGap` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aGap_sp6_0 :
    ltS1aGap_boxOk 6 ⟨1792, 1793, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_1 :
    ltS1aGap_boxOk 6 ⟨1793, 1794, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_2 :
    ltS1aGap_boxOk 6 ⟨1794, 1795, 256, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_3 :
    ltS1aGap_boxOk 6 ⟨1795, 1796, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_4 :
    ltS1aGap_boxOk 6 ⟨1796, 1797, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_5 :
    ltS1aGap_boxOk 6 ⟨1797, 1798, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_6 :
    ltS1aGap_boxOk 6 ⟨1798, 1799, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_7 :
    ltS1aGap_boxOk 6 ⟨1799, 1800, 256, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_8 :
    ltS1aGap_boxOk 6 ⟨900, 901, 128, 17, 9, 2⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_9 :
    ltS1aGap_boxOk 6 ⟨901, 902, 128, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_10 :
    ltS1aGap_boxOk 6 ⟨902, 903, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_11 :
    ltS1aGap_boxOk 6 ⟨903, 904, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_12 :
    ltS1aGap_boxOk 6 ⟨904, 905, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_13 :
    ltS1aGap_boxOk 6 ⟨905, 906, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_14 :
    ltS1aGap_boxOk 6 ⟨906, 907, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_15 :
    ltS1aGap_boxOk 6 ⟨907, 908, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_16 :
    ltS1aGap_boxOk 6 ⟨908, 909, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_17 :
    ltS1aGap_boxOk 6 ⟨909, 910, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_18 :
    ltS1aGap_boxOk 6 ⟨910, 911, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_19 :
    ltS1aGap_boxOk 6 ⟨911, 912, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_20 :
    ltS1aGap_boxOk 6 ⟨912, 913, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_21 :
    ltS1aGap_boxOk 6 ⟨913, 915, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_22 :
    ltS1aGap_boxOk 6 ⟨915, 917, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_23 :
    ltS1aGap_boxOk 6 ⟨917, 919, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_24 :
    ltS1aGap_boxOk 6 ⟨919, 921, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_25 :
    ltS1aGap_boxOk 6 ⟨921, 923, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_26 :
    ltS1aGap_boxOk 6 ⟨923, 925, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_27 :
    ltS1aGap_boxOk 6 ⟨925, 927, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_28 :
    ltS1aGap_boxOk 6 ⟨927, 929, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_29 :
    ltS1aGap_boxOk 6 ⟨929, 931, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_30 :
    ltS1aGap_boxOk 6 ⟨931, 933, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_31 :
    ltS1aGap_boxOk 6 ⟨933, 935, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_32 :
    ltS1aGap_boxOk 6 ⟨935, 937, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_33 :
    ltS1aGap_boxOk 6 ⟨937, 939, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_34 :
    ltS1aGap_boxOk 6 ⟨939, 941, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_35 :
    ltS1aGap_boxOk 6 ⟨941, 943, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_36 :
    ltS1aGap_boxOk 6 ⟨943, 945, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_37 :
    ltS1aGap_boxOk 6 ⟨945, 947, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_38 :
    ltS1aGap_boxOk 6 ⟨947, 949, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_39 :
    ltS1aGap_boxOk 6 ⟨949, 951, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_40 :
    ltS1aGap_boxOk 6 ⟨951, 953, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_41 :
    ltS1aGap_boxOk 6 ⟨953, 957, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_42 :
    ltS1aGap_boxOk 6 ⟨957, 961, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_43 :
    ltS1aGap_boxOk 6 ⟨961, 965, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_44 :
    ltS1aGap_boxOk 6 ⟨965, 969, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_45 :
    ltS1aGap_boxOk 6 ⟨969, 973, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_46 :
    ltS1aGap_boxOk 6 ⟨973, 977, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_47 :
    ltS1aGap_boxOk 6 ⟨977, 981, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_48 :
    ltS1aGap_boxOk 6 ⟨981, 985, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_49 :
    ltS1aGap_boxOk 6 ⟨985, 989, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_50 :
    ltS1aGap_boxOk 6 ⟨989, 993, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_51 :
    ltS1aGap_boxOk 6 ⟨993, 997, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_52 :
    ltS1aGap_boxOk 6 ⟨997, 1001, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_53 :
    ltS1aGap_boxOk 6 ⟨1001, 1005, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_54 :
    ltS1aGap_boxOk 6 ⟨1005, 1009, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_55 :
    ltS1aGap_boxOk 6 ⟨1009, 1013, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_56 :
    ltS1aGap_boxOk 6 ⟨1013, 1017, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_57 :
    ltS1aGap_boxOk 6 ⟨1017, 1021, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_58 :
    ltS1aGap_boxOk 6 ⟨1021, 1025, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_59 :
    ltS1aGap_boxOk 6 ⟨1025, 1029, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_60 :
    ltS1aGap_boxOk 6 ⟨1029, 1033, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_61 :
    ltS1aGap_boxOk 6 ⟨1033, 1037, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_62 :
    ltS1aGap_boxOk 6 ⟨1037, 1041, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_63 :
    ltS1aGap_boxOk 6 ⟨1041, 1045, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_64 :
    ltS1aGap_boxOk 6 ⟨1045, 1049, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_65 :
    ltS1aGap_boxOk 6 ⟨1049, 1053, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_66 :
    ltS1aGap_boxOk 6 ⟨1053, 1057, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_67 :
    ltS1aGap_boxOk 6 ⟨1057, 1061, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_68 :
    ltS1aGap_boxOk 6 ⟨1061, 1065, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_69 :
    ltS1aGap_boxOk 6 ⟨1065, 1069, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_70 :
    ltS1aGap_boxOk 6 ⟨1069, 1073, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_71 :
    ltS1aGap_boxOk 6 ⟨1073, 1077, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_72 :
    ltS1aGap_boxOk 6 ⟨1077, 1081, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_73 :
    ltS1aGap_boxOk 6 ⟨1081, 1085, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_74 :
    ltS1aGap_boxOk 6 ⟨1085, 1089, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_75 :
    ltS1aGap_boxOk 6 ⟨1089, 1093, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_76 :
    ltS1aGap_boxOk 6 ⟨1093, 1097, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_77 :
    ltS1aGap_boxOk 6 ⟨1097, 1101, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_78 :
    ltS1aGap_boxOk 6 ⟨1101, 1105, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_79 :
    ltS1aGap_boxOk 6 ⟨1105, 1109, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_80 :
    ltS1aGap_boxOk 6 ⟨1109, 1117, 128, 16, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_81 :
    ltS1aGap_boxOk 6 ⟨1117, 1125, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_82 :
    ltS1aGap_boxOk 6 ⟨1125, 1133, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_83 :
    ltS1aGap_boxOk 6 ⟨1133, 1141, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_84 :
    ltS1aGap_boxOk 6 ⟨1141, 1149, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_85 :
    ltS1aGap_boxOk 6 ⟨1149, 1157, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_86 :
    ltS1aGap_boxOk 6 ⟨1157, 1165, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_87 :
    ltS1aGap_boxOk 6 ⟨1165, 1173, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_88 :
    ltS1aGap_boxOk 6 ⟨1173, 1181, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_89 :
    ltS1aGap_boxOk 6 ⟨1181, 1189, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_90 :
    ltS1aGap_boxOk 6 ⟨1189, 1197, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_91 :
    ltS1aGap_boxOk 6 ⟨1197, 1205, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_92 :
    ltS1aGap_boxOk 6 ⟨1205, 1213, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_93 :
    ltS1aGap_boxOk 6 ⟨1213, 1221, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_94 :
    ltS1aGap_boxOk 6 ⟨1221, 1229, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_95 :
    ltS1aGap_boxOk 6 ⟨1229, 1237, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_96 :
    ltS1aGap_boxOk 6 ⟨1237, 1245, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_97 :
    ltS1aGap_boxOk 6 ⟨1245, 1253, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_98 :
    ltS1aGap_boxOk 6 ⟨1253, 1261, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_99 :
    ltS1aGap_boxOk 6 ⟨1261, 1269, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_100 :
    ltS1aGap_boxOk 6 ⟨1269, 1277, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_101 :
    ltS1aGap_boxOk 6 ⟨1277, 1285, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_102 :
    ltS1aGap_boxOk 6 ⟨1285, 1293, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_103 :
    ltS1aGap_boxOk 6 ⟨1293, 1301, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_104 :
    ltS1aGap_boxOk 6 ⟨1301, 1309, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_105 :
    ltS1aGap_boxOk 6 ⟨1309, 1317, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_106 :
    ltS1aGap_boxOk 6 ⟨1317, 1325, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_107 :
    ltS1aGap_boxOk 6 ⟨1325, 1341, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_108 :
    ltS1aGap_boxOk 6 ⟨1341, 1357, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_109 :
    ltS1aGap_boxOk 6 ⟨1357, 1373, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_110 :
    ltS1aGap_boxOk 6 ⟨1373, 1389, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_111 :
    ltS1aGap_boxOk 6 ⟨1389, 1405, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_112 :
    ltS1aGap_boxOk 6 ⟨1405, 1421, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_113 :
    ltS1aGap_boxOk 6 ⟨1421, 1437, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_114 :
    ltS1aGap_boxOk 6 ⟨1437, 1453, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_115 :
    ltS1aGap_boxOk 6 ⟨1453, 1469, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_116 :
    ltS1aGap_boxOk 6 ⟨1469, 1485, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_117 :
    ltS1aGap_boxOk 6 ⟨1485, 1501, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_118 :
    ltS1aGap_boxOk 6 ⟨1501, 1517, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_119 :
    ltS1aGap_boxOk 6 ⟨1517, 1533, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_120 :
    ltS1aGap_boxOk 6 ⟨1533, 1549, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_121 :
    ltS1aGap_boxOk 6 ⟨1549, 1565, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_122 :
    ltS1aGap_boxOk 6 ⟨1565, 1581, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_123 :
    ltS1aGap_boxOk 6 ⟨1581, 1597, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_124 :
    ltS1aGap_boxOk 6 ⟨1597, 1629, 128, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_125 :
    ltS1aGap_boxOk 6 ⟨1629, 1661, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_126 :
    ltS1aGap_boxOk 6 ⟨1661, 1693, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_127 :
    ltS1aGap_boxOk 6 ⟨1693, 1725, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_128 :
    ltS1aGap_boxOk 6 ⟨1725, 1757, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_129 :
    ltS1aGap_boxOk 6 ⟨1757, 1789, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_130 :
    ltS1aGap_boxOk 6 ⟨1789, 1821, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_131 :
    ltS1aGap_boxOk 6 ⟨1821, 1853, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_132 :
    ltS1aGap_boxOk 6 ⟨1853, 1885, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_133 :
    ltS1aGap_boxOk 6 ⟨1885, 1917, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_134 :
    ltS1aGap_boxOk 6 ⟨1917, 1949, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_135 :
    ltS1aGap_boxOk 6 ⟨1949, 1981, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_136 :
    ltS1aGap_boxOk 6 ⟨1981, 2013, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_137 :
    ltS1aGap_boxOk 6 ⟨2013, 2077, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_138 :
    ltS1aGap_boxOk 6 ⟨2077, 2141, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_139 :
    ltS1aGap_boxOk 6 ⟨2141, 2205, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_140 :
    ltS1aGap_boxOk 6 ⟨2205, 2269, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_141 :
    ltS1aGap_boxOk 6 ⟨2269, 2333, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_142 :
    ltS1aGap_boxOk 6 ⟨2333, 2397, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_143 :
    ltS1aGap_boxOk 6 ⟨2397, 2461, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_144 :
    ltS1aGap_boxOk 6 ⟨2461, 2525, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_145 :
    ltS1aGap_boxOk 6 ⟨2525, 2589, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_146 :
    ltS1aGap_boxOk 6 ⟨2589, 2653, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_147 :
    ltS1aGap_boxOk 6 ⟨2653, 2717, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_148 :
    ltS1aGap_boxOk 6 ⟨2717, 2845, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_149 :
    ltS1aGap_boxOk 6 ⟨2845, 2973, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_150 :
    ltS1aGap_boxOk 6 ⟨2973, 3101, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_151 :
    ltS1aGap_boxOk 6 ⟨3101, 3229, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_152 :
    ltS1aGap_boxOk 6 ⟨3229, 3357, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_153 :
    ltS1aGap_boxOk 6 ⟨3357, 3485, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_154 :
    ltS1aGap_boxOk 6 ⟨3485, 3613, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_155 :
    ltS1aGap_boxOk 6 ⟨3613, 3741, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_156 :
    ltS1aGap_boxOk 6 ⟨3741, 3869, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_157 :
    ltS1aGap_boxOk 6 ⟨3869, 3997, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_158 :
    ltS1aGap_boxOk 6 ⟨3997, 4253, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_159 :
    ltS1aGap_boxOk 6 ⟨4253, 4509, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_160 :
    ltS1aGap_boxOk 6 ⟨4509, 4765, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_161 :
    ltS1aGap_boxOk 6 ⟨9530, 9885, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_162 :
    ltS1aGap_boxOk 6 ⟨9885, 10240, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp6_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      6 40 1
      1029 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      6 40 1
      7 1 (ltS1aGap_sp6_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_59 <|
  hr
private theorem ltS1aGap_sp6_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      6 40 1
      1533 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      6 40 1
      1029 128 (ltS1aGap_sp6_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_119 <|
  hr
private theorem ltS1aGap_sp6_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      6 40 1
      1533 128 ltS1aGap_sp6_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp6_162 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aGap_sp6_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      6 40 1
      7 1 ltS1aGap_sp6_boxes = true :=
  ltS1aGap_sp6_ok_s0 <|
  ltS1aGap_sp6_ok_s1 <|
  ltS1aGap_sp6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
