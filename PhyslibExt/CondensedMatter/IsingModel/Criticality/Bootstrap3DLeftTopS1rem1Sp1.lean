/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem1Core

/-!
# Single Spin Chunk 1 for `[0.50225, 0.502625] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1rem1` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem1_sp4_0 :
    ltS1rem1_boxOk 4 ⟨640, 641, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_1 :
    ltS1rem1_boxOk 4 ⟨641, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_2 :
    ltS1rem1_boxOk 4 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_3 :
    ltS1rem1_boxOk 4 ⟨647, 655, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_4 :
    ltS1rem1_boxOk 4 ⟨655, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_5 :
    ltS1rem1_boxOk 4 ⟨663, 671, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_6 :
    ltS1rem1_boxOk 4 ⟨671, 679, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_7 :
    ltS1rem1_boxOk 4 ⟨679, 687, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_8 :
    ltS1rem1_boxOk 4 ⟨687, 695, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_9 :
    ltS1rem1_boxOk 4 ⟨695, 703, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_10 :
    ltS1rem1_boxOk 4 ⟨703, 711, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_11 :
    ltS1rem1_boxOk 4 ⟨711, 719, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_12 :
    ltS1rem1_boxOk 4 ⟨719, 727, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_13 :
    ltS1rem1_boxOk 4 ⟨727, 735, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_14 :
    ltS1rem1_boxOk 4 ⟨735, 743, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_15 :
    ltS1rem1_boxOk 4 ⟨743, 751, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_16 :
    ltS1rem1_boxOk 4 ⟨751, 759, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_17 :
    ltS1rem1_boxOk 4 ⟨759, 767, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_18 :
    ltS1rem1_boxOk 4 ⟨767, 775, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_19 :
    ltS1rem1_boxOk 4 ⟨775, 783, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_20 :
    ltS1rem1_boxOk 4 ⟨783, 791, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_21 :
    ltS1rem1_boxOk 4 ⟨791, 799, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_22 :
    ltS1rem1_boxOk 4 ⟨799, 807, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_23 :
    ltS1rem1_boxOk 4 ⟨807, 815, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_24 :
    ltS1rem1_boxOk 4 ⟨815, 823, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_25 :
    ltS1rem1_boxOk 4 ⟨823, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_26 :
    ltS1rem1_boxOk 4 ⟨831, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_27 :
    ltS1rem1_boxOk 4 ⟨839, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_28 :
    ltS1rem1_boxOk 4 ⟨847, 855, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_29 :
    ltS1rem1_boxOk 4 ⟨855, 859, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_30 :
    ltS1rem1_boxOk 4 ⟨859, 863, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_31 :
    ltS1rem1_boxOk 4 ⟨863, 867, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_32 :
    ltS1rem1_boxOk 4 ⟨867, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_33 :
    ltS1rem1_boxOk 4 ⟨871, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_34 :
    ltS1rem1_boxOk 4 ⟨875, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_35 :
    ltS1rem1_boxOk 4 ⟨879, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_36 :
    ltS1rem1_boxOk 4 ⟨883, 887, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_37 :
    ltS1rem1_boxOk 4 ⟨887, 891, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_38 :
    ltS1rem1_boxOk 4 ⟨891, 895, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_39 :
    ltS1rem1_boxOk 4 ⟨895, 897, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_40 :
    ltS1rem1_boxOk 4 ⟨897, 899, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_41 :
    ltS1rem1_boxOk 4 ⟨899, 901, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_42 :
    ltS1rem1_boxOk 4 ⟨901, 903, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_43 :
    ltS1rem1_boxOk 4 ⟨903, 905, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_44 :
    ltS1rem1_boxOk 4 ⟨905, 907, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_45 :
    ltS1rem1_boxOk 4 ⟨907, 909, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_46 :
    ltS1rem1_boxOk 4 ⟨909, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_47 :
    ltS1rem1_boxOk 4 ⟨911, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_48 :
    ltS1rem1_boxOk 4 ⟨913, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_49 :
    ltS1rem1_boxOk 4 ⟨915, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_50 :
    ltS1rem1_boxOk 4 ⟨917, 919, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_51 :
    ltS1rem1_boxOk 4 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_52 :
    ltS1rem1_boxOk 4 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_53 :
    ltS1rem1_boxOk 4 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_54 :
    ltS1rem1_boxOk 4 ⟨925, 927, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_55 :
    ltS1rem1_boxOk 4 ⟨927, 931, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_56 :
    ltS1rem1_boxOk 4 ⟨931, 935, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_57 :
    ltS1rem1_boxOk 4 ⟨935, 939, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_58 :
    ltS1rem1_boxOk 4 ⟨939, 943, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_59 :
    ltS1rem1_boxOk 4 ⟨943, 947, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_60 :
    ltS1rem1_boxOk 4 ⟨947, 951, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_61 :
    ltS1rem1_boxOk 4 ⟨951, 955, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_62 :
    ltS1rem1_boxOk 4 ⟨955, 959, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_63 :
    ltS1rem1_boxOk 4 ⟨959, 963, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_64 :
    ltS1rem1_boxOk 4 ⟨963, 967, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_65 :
    ltS1rem1_boxOk 4 ⟨967, 975, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_66 :
    ltS1rem1_boxOk 4 ⟨975, 983, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_67 :
    ltS1rem1_boxOk 4 ⟨983, 991, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_68 :
    ltS1rem1_boxOk 4 ⟨991, 999, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_69 :
    ltS1rem1_boxOk 4 ⟨999, 1007, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_70 :
    ltS1rem1_boxOk 4 ⟨1007, 1015, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_71 :
    ltS1rem1_boxOk 4 ⟨1015, 1023, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_72 :
    ltS1rem1_boxOk 4 ⟨1023, 1031, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_73 :
    ltS1rem1_boxOk 4 ⟨1031, 1039, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_74 :
    ltS1rem1_boxOk 4 ⟨1039, 1047, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_75 :
    ltS1rem1_boxOk 4 ⟨1047, 1055, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_76 :
    ltS1rem1_boxOk 4 ⟨1055, 1063, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_77 :
    ltS1rem1_boxOk 4 ⟨1063, 1079, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_78 :
    ltS1rem1_boxOk 4 ⟨1079, 1095, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_79 :
    ltS1rem1_boxOk 4 ⟨1095, 1111, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_80 :
    ltS1rem1_boxOk 4 ⟨1111, 1127, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_81 :
    ltS1rem1_boxOk 4 ⟨1127, 1143, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_82 :
    ltS1rem1_boxOk 4 ⟨1143, 1159, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_83 :
    ltS1rem1_boxOk 4 ⟨1159, 1175, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_84 :
    ltS1rem1_boxOk 4 ⟨1175, 1191, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_85 :
    ltS1rem1_boxOk 4 ⟨1191, 1207, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_86 :
    ltS1rem1_boxOk 4 ⟨1207, 1223, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_87 :
    ltS1rem1_boxOk 4 ⟨1223, 1239, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_88 :
    ltS1rem1_boxOk 4 ⟨1239, 1255, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_89 :
    ltS1rem1_boxOk 4 ⟨1255, 1271, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_90 :
    ltS1rem1_boxOk 4 ⟨1271, 1287, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_91 :
    ltS1rem1_boxOk 4 ⟨1287, 1303, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_92 :
    ltS1rem1_boxOk 4 ⟨1303, 1335, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_93 :
    ltS1rem1_boxOk 4 ⟨1335, 1367, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_94 :
    ltS1rem1_boxOk 4 ⟨1367, 1399, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_95 :
    ltS1rem1_boxOk 4 ⟨1399, 1431, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_96 :
    ltS1rem1_boxOk 4 ⟨1431, 1463, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_97 :
    ltS1rem1_boxOk 4 ⟨1463, 1495, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_98 :
    ltS1rem1_boxOk 4 ⟨1495, 1527, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_99 :
    ltS1rem1_boxOk 4 ⟨1527, 1559, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_100 :
    ltS1rem1_boxOk 4 ⟨1559, 1591, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_101 :
    ltS1rem1_boxOk 4 ⟨1591, 1623, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_102 :
    ltS1rem1_boxOk 4 ⟨1623, 1655, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_103 :
    ltS1rem1_boxOk 4 ⟨1655, 1687, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_104 :
    ltS1rem1_boxOk 4 ⟨1687, 1719, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_105 :
    ltS1rem1_boxOk 4 ⟨1719, 1751, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_106 :
    ltS1rem1_boxOk 4 ⟨1751, 1783, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_107 :
    ltS1rem1_boxOk 4 ⟨1783, 1847, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_108 :
    ltS1rem1_boxOk 4 ⟨1847, 1911, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_109 :
    ltS1rem1_boxOk 4 ⟨1911, 1975, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_110 :
    ltS1rem1_boxOk 4 ⟨1975, 2039, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_111 :
    ltS1rem1_boxOk 4 ⟨2039, 2103, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_112 :
    ltS1rem1_boxOk 4 ⟨2103, 2167, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_113 :
    ltS1rem1_boxOk 4 ⟨2167, 2231, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_114 :
    ltS1rem1_boxOk 4 ⟨2231, 2295, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_115 :
    ltS1rem1_boxOk 4 ⟨2295, 2359, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_116 :
    ltS1rem1_boxOk 4 ⟨2359, 2423, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_117 :
    ltS1rem1_boxOk 4 ⟨2423, 2487, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_118 :
    ltS1rem1_boxOk 4 ⟨2487, 2551, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_119 :
    ltS1rem1_boxOk 4 ⟨2551, 2679, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_120 :
    ltS1rem1_boxOk 4 ⟨2679, 2807, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_121 :
    ltS1rem1_boxOk 4 ⟨2807, 2935, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_122 :
    ltS1rem1_boxOk 4 ⟨2935, 3063, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_123 :
    ltS1rem1_boxOk 4 ⟨3063, 3191, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_124 :
    ltS1rem1_boxOk 4 ⟨3191, 3319, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_125 :
    ltS1rem1_boxOk 4 ⟨3319, 3447, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_126 :
    ltS1rem1_boxOk 4 ⟨3447, 3575, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_127 :
    ltS1rem1_boxOk 4 ⟨3575, 3703, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_128 :
    ltS1rem1_boxOk 4 ⟨3703, 3831, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_129 :
    ltS1rem1_boxOk 4 ⟨3831, 4087, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_130 :
    ltS1rem1_boxOk 4 ⟨4087, 4343, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_131 :
    ltS1rem1_boxOk 4 ⟨4343, 4599, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_132 :
    ltS1rem1_boxOk 4 ⟨4599, 4855, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_133 :
    ltS1rem1_boxOk 4 ⟨4855, 5111, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_134 :
    ltS1rem1_boxOk 4 ⟨5111, 5367, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_135 :
    ltS1rem1_boxOk 4 ⟨5367, 5623, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_136 :
    ltS1rem1_boxOk 4 ⟨5623, 5879, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_137 :
    ltS1rem1_boxOk 4 ⟨5879, 6135, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_138 :
    ltS1rem1_boxOk 4 ⟨6135, 6391, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_139 :
    ltS1rem1_boxOk 4 ⟨6391, 6903, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_140 :
    ltS1rem1_boxOk 4 ⟨13806, 14583, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_141 :
    ltS1rem1_boxOk 4 ⟨14583, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem1_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      4 60 1
      947 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      4 60 1
      5 1 (ltS1rem1_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_59 <|
  hr
private theorem ltS1rem1_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      4 60 1
      2679 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      4 60 1
      947 128 (ltS1rem1_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_119 <|
  hr
private theorem ltS1rem1_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      4 60 1
      2679 128 ltS1rem1_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem1_sp4_141 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem1_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem1_m11 ltS1rem1_m11Col ltS1rem1_hsI
      4 60 1
      5 1 ltS1rem1_sp4_boxes = true :=
  ltS1rem1_sp4_ok_s0 <|
  ltS1rem1_sp4_ok_s1 <|
  ltS1rem1_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
