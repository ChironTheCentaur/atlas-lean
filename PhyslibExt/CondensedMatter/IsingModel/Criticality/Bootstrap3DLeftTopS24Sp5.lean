/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS24Core

/-!
# Single Spin Chunk 5 for `[0.5048, 0.5051] x [1.19, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [12..12]` for `ltS24` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS24_sp12_0 :
    ltS24_boxOk 12 ⟨3328, 3329, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_1 :
    ltS24_boxOk 12 ⟨3329, 3330, 256, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_2 :
    ltS24_boxOk 12 ⟨1665, 1666, 128, 24, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_3 :
    ltS24_boxOk 12 ⟨1666, 1667, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_4 :
    ltS24_boxOk 12 ⟨1667, 1668, 128, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_5 :
    ltS24_boxOk 12 ⟨1668, 1669, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_6 :
    ltS24_boxOk 12 ⟨1669, 1670, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_7 :
    ltS24_boxOk 12 ⟨1670, 1671, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_8 :
    ltS24_boxOk 12 ⟨1671, 1672, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_9 :
    ltS24_boxOk 12 ⟨1672, 1673, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_10 :
    ltS24_boxOk 12 ⟨1673, 1674, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_11 :
    ltS24_boxOk 12 ⟨837, 838, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_12 :
    ltS24_boxOk 12 ⟨838, 839, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_13 :
    ltS24_boxOk 12 ⟨839, 840, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_14 :
    ltS24_boxOk 12 ⟨840, 841, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_15 :
    ltS24_boxOk 12 ⟨841, 842, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_16 :
    ltS24_boxOk 12 ⟨842, 843, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_17 :
    ltS24_boxOk 12 ⟨843, 844, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_18 :
    ltS24_boxOk 12 ⟨844, 845, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_19 :
    ltS24_boxOk 12 ⟨845, 846, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_20 :
    ltS24_boxOk 12 ⟨846, 847, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_21 :
    ltS24_boxOk 12 ⟨847, 848, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_22 :
    ltS24_boxOk 12 ⟨848, 849, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_23 :
    ltS24_boxOk 12 ⟨849, 850, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_24 :
    ltS24_boxOk 12 ⟨850, 851, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_25 :
    ltS24_boxOk 12 ⟨851, 852, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_26 :
    ltS24_boxOk 12 ⟨852, 853, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_27 :
    ltS24_boxOk 12 ⟨853, 854, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_28 :
    ltS24_boxOk 12 ⟨854, 855, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_29 :
    ltS24_boxOk 12 ⟨855, 856, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_30 :
    ltS24_boxOk 12 ⟨856, 857, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_31 :
    ltS24_boxOk 12 ⟨857, 858, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_32 :
    ltS24_boxOk 12 ⟨858, 859, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_33 :
    ltS24_boxOk 12 ⟨859, 860, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_34 :
    ltS24_boxOk 12 ⟨860, 861, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_35 :
    ltS24_boxOk 12 ⟨861, 862, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_36 :
    ltS24_boxOk 12 ⟨862, 863, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_37 :
    ltS24_boxOk 12 ⟨863, 864, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_38 :
    ltS24_boxOk 12 ⟨864, 865, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_39 :
    ltS24_boxOk 12 ⟨865, 866, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_40 :
    ltS24_boxOk 12 ⟨866, 867, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_41 :
    ltS24_boxOk 12 ⟨867, 869, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_42 :
    ltS24_boxOk 12 ⟨869, 871, 64, 24, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_43 :
    ltS24_boxOk 12 ⟨871, 873, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_44 :
    ltS24_boxOk 12 ⟨873, 875, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_45 :
    ltS24_boxOk 12 ⟨875, 877, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_46 :
    ltS24_boxOk 12 ⟨877, 879, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_47 :
    ltS24_boxOk 12 ⟨879, 881, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_48 :
    ltS24_boxOk 12 ⟨881, 883, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_49 :
    ltS24_boxOk 12 ⟨883, 885, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_50 :
    ltS24_boxOk 12 ⟨885, 887, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_51 :
    ltS24_boxOk 12 ⟨887, 889, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_52 :
    ltS24_boxOk 12 ⟨889, 891, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_53 :
    ltS24_boxOk 12 ⟨891, 893, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_54 :
    ltS24_boxOk 12 ⟨893, 895, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_55 :
    ltS24_boxOk 12 ⟨895, 897, 64, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_56 :
    ltS24_boxOk 12 ⟨897, 899, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_57 :
    ltS24_boxOk 12 ⟨899, 901, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_58 :
    ltS24_boxOk 12 ⟨901, 903, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_59 :
    ltS24_boxOk 12 ⟨903, 905, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_60 :
    ltS24_boxOk 12 ⟨905, 907, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_61 :
    ltS24_boxOk 12 ⟨907, 909, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_62 :
    ltS24_boxOk 12 ⟨909, 911, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_63 :
    ltS24_boxOk 12 ⟨911, 913, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_64 :
    ltS24_boxOk 12 ⟨913, 915, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_65 :
    ltS24_boxOk 12 ⟨915, 917, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_66 :
    ltS24_boxOk 12 ⟨917, 919, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_67 :
    ltS24_boxOk 12 ⟨919, 921, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_68 :
    ltS24_boxOk 12 ⟨921, 923, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_69 :
    ltS24_boxOk 12 ⟨923, 925, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_70 :
    ltS24_boxOk 12 ⟨925, 927, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_71 :
    ltS24_boxOk 12 ⟨927, 929, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_72 :
    ltS24_boxOk 12 ⟨929, 931, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_73 :
    ltS24_boxOk 12 ⟨931, 933, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_74 :
    ltS24_boxOk 12 ⟨933, 935, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_75 :
    ltS24_boxOk 12 ⟨935, 937, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_76 :
    ltS24_boxOk 12 ⟨937, 939, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_77 :
    ltS24_boxOk 12 ⟨939, 941, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_78 :
    ltS24_boxOk 12 ⟨941, 943, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_79 :
    ltS24_boxOk 12 ⟨943, 945, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_80 :
    ltS24_boxOk 12 ⟨945, 947, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_81 :
    ltS24_boxOk 12 ⟨947, 949, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_82 :
    ltS24_boxOk 12 ⟨949, 951, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_83 :
    ltS24_boxOk 12 ⟨951, 953, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_84 :
    ltS24_boxOk 12 ⟨953, 955, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_85 :
    ltS24_boxOk 12 ⟨955, 957, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_86 :
    ltS24_boxOk 12 ⟨957, 959, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_87 :
    ltS24_boxOk 12 ⟨959, 961, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_88 :
    ltS24_boxOk 12 ⟨961, 963, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_89 :
    ltS24_boxOk 12 ⟨963, 965, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_90 :
    ltS24_boxOk 12 ⟨965, 967, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_91 :
    ltS24_boxOk 12 ⟨967, 969, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_92 :
    ltS24_boxOk 12 ⟨969, 973, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_93 :
    ltS24_boxOk 12 ⟨973, 977, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_94 :
    ltS24_boxOk 12 ⟨977, 981, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_95 :
    ltS24_boxOk 12 ⟨981, 985, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_96 :
    ltS24_boxOk 12 ⟨985, 989, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_97 :
    ltS24_boxOk 12 ⟨989, 993, 64, 23, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_98 :
    ltS24_boxOk 12 ⟨993, 997, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_99 :
    ltS24_boxOk 12 ⟨997, 1001, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_100 :
    ltS24_boxOk 12 ⟨1001, 1005, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_101 :
    ltS24_boxOk 12 ⟨1005, 1009, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_102 :
    ltS24_boxOk 12 ⟨1009, 1013, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_103 :
    ltS24_boxOk 12 ⟨1013, 1017, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_104 :
    ltS24_boxOk 12 ⟨1017, 1021, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_105 :
    ltS24_boxOk 12 ⟨1021, 1025, 64, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_106 :
    ltS24_boxOk 12 ⟨1025, 1029, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_107 :
    ltS24_boxOk 12 ⟨1029, 1033, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_108 :
    ltS24_boxOk 12 ⟨1033, 1037, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_109 :
    ltS24_boxOk 12 ⟨1037, 1041, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_110 :
    ltS24_boxOk 12 ⟨1041, 1045, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_111 :
    ltS24_boxOk 12 ⟨1045, 1049, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_112 :
    ltS24_boxOk 12 ⟨1049, 1053, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_113 :
    ltS24_boxOk 12 ⟨1053, 1057, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_114 :
    ltS24_boxOk 12 ⟨1057, 1061, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_115 :
    ltS24_boxOk 12 ⟨1061, 1065, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_116 :
    ltS24_boxOk 12 ⟨1065, 1069, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_117 :
    ltS24_boxOk 12 ⟨1069, 1073, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_118 :
    ltS24_boxOk 12 ⟨1073, 1077, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_119 :
    ltS24_boxOk 12 ⟨1077, 1081, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_120 :
    ltS24_boxOk 12 ⟨1081, 1085, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_121 :
    ltS24_boxOk 12 ⟨1085, 1089, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_122 :
    ltS24_boxOk 12 ⟨1089, 1093, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_123 :
    ltS24_boxOk 12 ⟨1093, 1097, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_124 :
    ltS24_boxOk 12 ⟨1097, 1101, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_125 :
    ltS24_boxOk 12 ⟨1101, 1105, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_126 :
    ltS24_boxOk 12 ⟨1105, 1113, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_127 :
    ltS24_boxOk 12 ⟨1113, 1121, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_128 :
    ltS24_boxOk 12 ⟨1121, 1129, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_129 :
    ltS24_boxOk 12 ⟨1129, 1137, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_130 :
    ltS24_boxOk 12 ⟨1137, 1145, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_131 :
    ltS24_boxOk 12 ⟨1145, 1153, 64, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_132 :
    ltS24_boxOk 12 ⟨1153, 1161, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_133 :
    ltS24_boxOk 12 ⟨1161, 1169, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_134 :
    ltS24_boxOk 12 ⟨1169, 1177, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_135 :
    ltS24_boxOk 12 ⟨1177, 1185, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_136 :
    ltS24_boxOk 12 ⟨1185, 1193, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_137 :
    ltS24_boxOk 12 ⟨1193, 1201, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_138 :
    ltS24_boxOk 12 ⟨1201, 1209, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_139 :
    ltS24_boxOk 12 ⟨1209, 1217, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_140 :
    ltS24_boxOk 12 ⟨1217, 1225, 64, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_141 :
    ltS24_boxOk 12 ⟨1225, 1233, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_142 :
    ltS24_boxOk 12 ⟨1233, 1241, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_143 :
    ltS24_boxOk 12 ⟨1241, 1249, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_144 :
    ltS24_boxOk 12 ⟨1249, 1257, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_145 :
    ltS24_boxOk 12 ⟨1257, 1265, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_146 :
    ltS24_boxOk 12 ⟨1265, 1273, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_147 :
    ltS24_boxOk 12 ⟨1273, 1281, 64, 21, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_148 :
    ltS24_boxOk 12 ⟨1281, 1289, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_149 :
    ltS24_boxOk 12 ⟨1289, 1297, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_150 :
    ltS24_boxOk 12 ⟨1297, 1305, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_151 :
    ltS24_boxOk 12 ⟨1305, 1313, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_152 :
    ltS24_boxOk 12 ⟨1313, 1321, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_153 :
    ltS24_boxOk 12 ⟨1321, 1329, 64, 20, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_154 :
    ltS24_boxOk 12 ⟨1329, 1345, 64, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_155 :
    ltS24_boxOk 12 ⟨1345, 1361, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_156 :
    ltS24_boxOk 12 ⟨1361, 1377, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_157 :
    ltS24_boxOk 12 ⟨1377, 1393, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_158 :
    ltS24_boxOk 12 ⟨1393, 1409, 64, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_159 :
    ltS24_boxOk 12 ⟨1409, 1425, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_160 :
    ltS24_boxOk 12 ⟨1425, 1441, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_161 :
    ltS24_boxOk 12 ⟨1441, 1457, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_162 :
    ltS24_boxOk 12 ⟨1457, 1473, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_163 :
    ltS24_boxOk 12 ⟨1473, 1489, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_164 :
    ltS24_boxOk 12 ⟨1489, 1505, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_165 :
    ltS24_boxOk 12 ⟨1505, 1521, 64, 19, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_166 :
    ltS24_boxOk 12 ⟨1521, 1537, 64, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_167 :
    ltS24_boxOk 12 ⟨1537, 1553, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_168 :
    ltS24_boxOk 12 ⟨1553, 1569, 64, 18, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_169 :
    ltS24_boxOk 12 ⟨1569, 1585, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_170 :
    ltS24_boxOk 12 ⟨1585, 1601, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_171 :
    ltS24_boxOk 12 ⟨1601, 1617, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_172 :
    ltS24_boxOk 12 ⟨1617, 1633, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_173 :
    ltS24_boxOk 12 ⟨1633, 1649, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_174 :
    ltS24_boxOk 12 ⟨1649, 1665, 64, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_175 :
    ltS24_boxOk 12 ⟨1665, 1681, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_176 :
    ltS24_boxOk 12 ⟨1681, 1697, 64, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_177 :
    ltS24_boxOk 12 ⟨1697, 1729, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_178 :
    ltS24_boxOk 12 ⟨1729, 1761, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_179 :
    ltS24_boxOk 12 ⟨1761, 1793, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_180 :
    ltS24_boxOk 12 ⟨1793, 1825, 64, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_181 :
    ltS24_boxOk 12 ⟨1825, 1857, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_182 :
    ltS24_boxOk 12 ⟨1857, 1889, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_183 :
    ltS24_boxOk 12 ⟨1889, 1921, 64, 16, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_184 :
    ltS24_boxOk 12 ⟨1921, 1953, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_185 :
    ltS24_boxOk 12 ⟨1953, 1985, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_186 :
    ltS24_boxOk 12 ⟨1985, 2017, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_187 :
    ltS24_boxOk 12 ⟨2017, 2049, 64, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_188 :
    ltS24_boxOk 12 ⟨2049, 2081, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_189 :
    ltS24_boxOk 12 ⟨2081, 2113, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_190 :
    ltS24_boxOk 12 ⟨2113, 2145, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_191 :
    ltS24_boxOk 12 ⟨2145, 2177, 64, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_192 :
    ltS24_boxOk 12 ⟨2177, 2209, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_193 :
    ltS24_boxOk 12 ⟨2209, 2241, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_194 :
    ltS24_boxOk 12 ⟨2241, 2273, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_195 :
    ltS24_boxOk 12 ⟨2273, 2305, 64, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_196 :
    ltS24_boxOk 12 ⟨2305, 2337, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_197 :
    ltS24_boxOk 12 ⟨2337, 2369, 64, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_198 :
    ltS24_boxOk 12 ⟨2369, 2433, 64, 12, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_199 :
    ltS24_boxOk 12 ⟨2433, 2497, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_200 :
    ltS24_boxOk 12 ⟨2497, 2561, 64, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_201 :
    ltS24_boxOk 12 ⟨2561, 2625, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_202 :
    ltS24_boxOk 12 ⟨2625, 2689, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_203 :
    ltS24_boxOk 12 ⟨2689, 2753, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_204 :
    ltS24_boxOk 12 ⟨2753, 2817, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_205 :
    ltS24_boxOk 12 ⟨2817, 2881, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_206 :
    ltS24_boxOk 12 ⟨2881, 2945, 64, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_207 :
    ltS24_boxOk 12 ⟨2945, 3009, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_208 :
    ltS24_boxOk 12 ⟨3009, 3073, 64, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_209 :
    ltS24_boxOk 12 ⟨3073, 3137, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_210 :
    ltS24_boxOk 12 ⟨3137, 3201, 64, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_211 :
    ltS24_boxOk 12 ⟨3201, 3265, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_212 :
    ltS24_boxOk 12 ⟨3265, 3329, 64, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_213 :
    ltS24_boxOk 12 ⟨3329, 3393, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_214 :
    ltS24_boxOk 12 ⟨3393, 3457, 64, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_215 :
    ltS24_boxOk 12 ⟨3457, 3521, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_216 :
    ltS24_boxOk 12 ⟨3521, 3585, 64, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_217 :
    ltS24_boxOk 12 ⟨3585, 3649, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_218 :
    ltS24_boxOk 12 ⟨3649, 3777, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_219 :
    ltS24_boxOk 12 ⟨3777, 3840, 64, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS24_sp12_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      905 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      13 1 (ltS24_sp12_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_59 <|
  hr
private theorem ltS24_sp12_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      1081 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      905 64 (ltS24_sp12_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_119 <|
  hr
private theorem ltS24_sp12_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      1793 64 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      1081 64 (ltS24_sp12_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_179 <|
  hr
private theorem ltS24_sp12_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      1793 64 ltS24_sp12_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_218 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS24_sp12_219 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS24_sp12_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS24_m11 ltS24_m11Col ltS24_hsI
      12 60 1
      13 1 ltS24_sp12_boxes = true :=
  ltS24_sp12_ok_s0 <|
  ltS24_sp12_ok_s1 <|
  ltS24_sp12_ok_s2 <|
  ltS24_sp12_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
