/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aaCore

/-!
# Single-Correlator Spinning Continuum Chunk 1 for `[0.500000, 0.500750], e >= 1.0900` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1aa` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aa_sp4_0 :
    ltS1aa_boxOk 4 ⟨640, 641, 128, 18, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_1 :
    ltS1aa_boxOk 4 ⟨641, 643, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_2 :
    ltS1aa_boxOk 4 ⟨643, 647, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_3 :
    ltS1aa_boxOk 4 ⟨647, 651, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_4 :
    ltS1aa_boxOk 4 ⟨651, 655, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_5 :
    ltS1aa_boxOk 4 ⟨655, 659, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_6 :
    ltS1aa_boxOk 4 ⟨659, 667, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_7 :
    ltS1aa_boxOk 4 ⟨667, 675, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_8 :
    ltS1aa_boxOk 4 ⟨675, 683, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_9 :
    ltS1aa_boxOk 4 ⟨683, 691, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_10 :
    ltS1aa_boxOk 4 ⟨691, 699, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_11 :
    ltS1aa_boxOk 4 ⟨699, 707, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_12 :
    ltS1aa_boxOk 4 ⟨707, 715, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_13 :
    ltS1aa_boxOk 4 ⟨715, 723, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_14 :
    ltS1aa_boxOk 4 ⟨723, 731, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_15 :
    ltS1aa_boxOk 4 ⟨731, 739, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_16 :
    ltS1aa_boxOk 4 ⟨739, 747, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_17 :
    ltS1aa_boxOk 4 ⟨747, 755, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_18 :
    ltS1aa_boxOk 4 ⟨755, 763, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_19 :
    ltS1aa_boxOk 4 ⟨763, 771, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_20 :
    ltS1aa_boxOk 4 ⟨771, 779, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_21 :
    ltS1aa_boxOk 4 ⟨779, 787, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_22 :
    ltS1aa_boxOk 4 ⟨787, 795, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_23 :
    ltS1aa_boxOk 4 ⟨795, 803, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_24 :
    ltS1aa_boxOk 4 ⟨803, 811, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_25 :
    ltS1aa_boxOk 4 ⟨811, 819, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_26 :
    ltS1aa_boxOk 4 ⟨819, 827, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_27 :
    ltS1aa_boxOk 4 ⟨827, 835, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_28 :
    ltS1aa_boxOk 4 ⟨835, 839, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_29 :
    ltS1aa_boxOk 4 ⟨839, 843, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_30 :
    ltS1aa_boxOk 4 ⟨843, 847, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_31 :
    ltS1aa_boxOk 4 ⟨847, 851, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_32 :
    ltS1aa_boxOk 4 ⟨851, 855, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_33 :
    ltS1aa_boxOk 4 ⟨855, 859, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_34 :
    ltS1aa_boxOk 4 ⟨859, 863, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_35 :
    ltS1aa_boxOk 4 ⟨863, 867, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_36 :
    ltS1aa_boxOk 4 ⟨867, 871, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_37 :
    ltS1aa_boxOk 4 ⟨871, 875, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_38 :
    ltS1aa_boxOk 4 ⟨875, 879, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_39 :
    ltS1aa_boxOk 4 ⟨879, 883, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_40 :
    ltS1aa_boxOk 4 ⟨883, 887, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_41 :
    ltS1aa_boxOk 4 ⟨887, 891, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_42 :
    ltS1aa_boxOk 4 ⟨891, 895, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_43 :
    ltS1aa_boxOk 4 ⟨895, 897, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_44 :
    ltS1aa_boxOk 4 ⟨897, 899, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_45 :
    ltS1aa_boxOk 4 ⟨899, 901, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_46 :
    ltS1aa_boxOk 4 ⟨901, 903, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_47 :
    ltS1aa_boxOk 4 ⟨903, 905, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_48 :
    ltS1aa_boxOk 4 ⟨905, 907, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_49 :
    ltS1aa_boxOk 4 ⟨907, 909, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_50 :
    ltS1aa_boxOk 4 ⟨909, 911, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_51 :
    ltS1aa_boxOk 4 ⟨911, 913, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_52 :
    ltS1aa_boxOk 4 ⟨913, 915, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_53 :
    ltS1aa_boxOk 4 ⟨915, 917, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_54 :
    ltS1aa_boxOk 4 ⟨917, 919, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_55 :
    ltS1aa_boxOk 4 ⟨919, 921, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_56 :
    ltS1aa_boxOk 4 ⟨921, 923, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_57 :
    ltS1aa_boxOk 4 ⟨923, 925, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_58 :
    ltS1aa_boxOk 4 ⟨925, 927, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_59 :
    ltS1aa_boxOk 4 ⟨927, 929, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_60 :
    ltS1aa_boxOk 4 ⟨929, 931, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_61 :
    ltS1aa_boxOk 4 ⟨931, 933, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_62 :
    ltS1aa_boxOk 4 ⟨933, 935, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_63 :
    ltS1aa_boxOk 4 ⟨935, 937, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_64 :
    ltS1aa_boxOk 4 ⟨937, 939, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_65 :
    ltS1aa_boxOk 4 ⟨939, 943, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_66 :
    ltS1aa_boxOk 4 ⟨943, 947, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_67 :
    ltS1aa_boxOk 4 ⟨947, 951, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_68 :
    ltS1aa_boxOk 4 ⟨951, 955, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_69 :
    ltS1aa_boxOk 4 ⟨955, 959, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_70 :
    ltS1aa_boxOk 4 ⟨959, 963, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_71 :
    ltS1aa_boxOk 4 ⟨963, 967, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_72 :
    ltS1aa_boxOk 4 ⟨967, 971, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_73 :
    ltS1aa_boxOk 4 ⟨971, 975, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_74 :
    ltS1aa_boxOk 4 ⟨975, 979, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_75 :
    ltS1aa_boxOk 4 ⟨979, 983, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_76 :
    ltS1aa_boxOk 4 ⟨983, 987, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_77 :
    ltS1aa_boxOk 4 ⟨987, 991, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_78 :
    ltS1aa_boxOk 4 ⟨991, 999, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_79 :
    ltS1aa_boxOk 4 ⟨999, 1007, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_80 :
    ltS1aa_boxOk 4 ⟨1007, 1015, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_81 :
    ltS1aa_boxOk 4 ⟨1015, 1023, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_82 :
    ltS1aa_boxOk 4 ⟨1023, 1031, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_83 :
    ltS1aa_boxOk 4 ⟨1031, 1039, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_84 :
    ltS1aa_boxOk 4 ⟨1039, 1047, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_85 :
    ltS1aa_boxOk 4 ⟨1047, 1055, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_86 :
    ltS1aa_boxOk 4 ⟨1055, 1063, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_87 :
    ltS1aa_boxOk 4 ⟨1063, 1071, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_88 :
    ltS1aa_boxOk 4 ⟨1071, 1079, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_89 :
    ltS1aa_boxOk 4 ⟨1079, 1087, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_90 :
    ltS1aa_boxOk 4 ⟨1087, 1095, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_91 :
    ltS1aa_boxOk 4 ⟨1095, 1103, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_92 :
    ltS1aa_boxOk 4 ⟨1103, 1111, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_93 :
    ltS1aa_boxOk 4 ⟨1111, 1127, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_94 :
    ltS1aa_boxOk 4 ⟨1127, 1143, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_95 :
    ltS1aa_boxOk 4 ⟨1143, 1159, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_96 :
    ltS1aa_boxOk 4 ⟨1159, 1175, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_97 :
    ltS1aa_boxOk 4 ⟨1175, 1191, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_98 :
    ltS1aa_boxOk 4 ⟨1191, 1207, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_99 :
    ltS1aa_boxOk 4 ⟨1207, 1223, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_100 :
    ltS1aa_boxOk 4 ⟨1223, 1239, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_101 :
    ltS1aa_boxOk 4 ⟨1239, 1255, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_102 :
    ltS1aa_boxOk 4 ⟨1255, 1271, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_103 :
    ltS1aa_boxOk 4 ⟨1271, 1287, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_104 :
    ltS1aa_boxOk 4 ⟨1287, 1303, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_105 :
    ltS1aa_boxOk 4 ⟨1303, 1319, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_106 :
    ltS1aa_boxOk 4 ⟨1319, 1335, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_107 :
    ltS1aa_boxOk 4 ⟨1335, 1351, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_108 :
    ltS1aa_boxOk 4 ⟨1351, 1367, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_109 :
    ltS1aa_boxOk 4 ⟨1367, 1383, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_110 :
    ltS1aa_boxOk 4 ⟨1383, 1415, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_111 :
    ltS1aa_boxOk 4 ⟨1415, 1447, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_112 :
    ltS1aa_boxOk 4 ⟨1447, 1479, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_113 :
    ltS1aa_boxOk 4 ⟨1479, 1511, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_114 :
    ltS1aa_boxOk 4 ⟨1511, 1543, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_115 :
    ltS1aa_boxOk 4 ⟨1543, 1575, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_116 :
    ltS1aa_boxOk 4 ⟨1575, 1607, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_117 :
    ltS1aa_boxOk 4 ⟨1607, 1639, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_118 :
    ltS1aa_boxOk 4 ⟨1639, 1671, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_119 :
    ltS1aa_boxOk 4 ⟨1671, 1703, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_120 :
    ltS1aa_boxOk 4 ⟨1703, 1735, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_121 :
    ltS1aa_boxOk 4 ⟨1735, 1767, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_122 :
    ltS1aa_boxOk 4 ⟨1767, 1799, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_123 :
    ltS1aa_boxOk 4 ⟨1799, 1831, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_124 :
    ltS1aa_boxOk 4 ⟨1831, 1863, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_125 :
    ltS1aa_boxOk 4 ⟨1863, 1927, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_126 :
    ltS1aa_boxOk 4 ⟨1927, 1991, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_127 :
    ltS1aa_boxOk 4 ⟨1991, 2055, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_128 :
    ltS1aa_boxOk 4 ⟨2055, 2119, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_129 :
    ltS1aa_boxOk 4 ⟨2119, 2183, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_130 :
    ltS1aa_boxOk 4 ⟨2183, 2247, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_131 :
    ltS1aa_boxOk 4 ⟨2247, 2311, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_132 :
    ltS1aa_boxOk 4 ⟨2311, 2375, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_133 :
    ltS1aa_boxOk 4 ⟨2375, 2439, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_134 :
    ltS1aa_boxOk 4 ⟨2439, 2503, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_135 :
    ltS1aa_boxOk 4 ⟨2503, 2567, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_136 :
    ltS1aa_boxOk 4 ⟨2567, 2631, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_137 :
    ltS1aa_boxOk 4 ⟨2631, 2759, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_138 :
    ltS1aa_boxOk 4 ⟨2759, 2887, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_139 :
    ltS1aa_boxOk 4 ⟨2887, 3015, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_140 :
    ltS1aa_boxOk 4 ⟨3015, 3143, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_141 :
    ltS1aa_boxOk 4 ⟨3143, 3271, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_142 :
    ltS1aa_boxOk 4 ⟨3271, 3399, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_143 :
    ltS1aa_boxOk 4 ⟨3399, 3527, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_144 :
    ltS1aa_boxOk 4 ⟨3527, 3655, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_145 :
    ltS1aa_boxOk 4 ⟨3655, 3783, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_146 :
    ltS1aa_boxOk 4 ⟨3783, 3911, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_147 :
    ltS1aa_boxOk 4 ⟨3911, 4167, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_148 :
    ltS1aa_boxOk 4 ⟨4167, 4423, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_149 :
    ltS1aa_boxOk 4 ⟨4423, 4679, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_150 :
    ltS1aa_boxOk 4 ⟨9358, 9799, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_151 :
    ltS1aa_boxOk 4 ⟨9799, 10240, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aa_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      4 40 1
      929 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      4 40 1
      5 1 (ltS1aa_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_59 <|
  hr
private theorem ltS1aa_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      4 40 1
      1703 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      4 40 1
      929 128 (ltS1aa_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_119 <|
  hr
private theorem ltS1aa_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      4 40 1
      1703 128 ltS1aa_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aa_sp4_151 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aa_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aa_m11 ltS1aa_m11Col ltS1aa_hsI
      4 40 1
      5 1 ltS1aa_sp4_boxes = true :=
  ltS1aa_sp4_ok_s0 <|
  ltS1aa_sp4_ok_s1 <|
  ltS1aa_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
