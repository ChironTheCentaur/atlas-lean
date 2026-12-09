/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem0Core

/-!
# Single Spin Chunk 1 for `[0.501828125, 0.50225] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS1rem0` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem0_sp4_0 :
    ltS1rem0_boxOk 4 ⟨640, 641, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_1 :
    ltS1rem0_boxOk 4 ⟨641, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_2 :
    ltS1rem0_boxOk 4 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_3 :
    ltS1rem0_boxOk 4 ⟨647, 655, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_4 :
    ltS1rem0_boxOk 4 ⟨655, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_5 :
    ltS1rem0_boxOk 4 ⟨663, 671, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_6 :
    ltS1rem0_boxOk 4 ⟨671, 679, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_7 :
    ltS1rem0_boxOk 4 ⟨679, 687, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_8 :
    ltS1rem0_boxOk 4 ⟨687, 695, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_9 :
    ltS1rem0_boxOk 4 ⟨695, 703, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_10 :
    ltS1rem0_boxOk 4 ⟨703, 711, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_11 :
    ltS1rem0_boxOk 4 ⟨711, 719, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_12 :
    ltS1rem0_boxOk 4 ⟨719, 727, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_13 :
    ltS1rem0_boxOk 4 ⟨727, 735, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_14 :
    ltS1rem0_boxOk 4 ⟨735, 743, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_15 :
    ltS1rem0_boxOk 4 ⟨743, 751, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_16 :
    ltS1rem0_boxOk 4 ⟨751, 759, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_17 :
    ltS1rem0_boxOk 4 ⟨759, 767, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_18 :
    ltS1rem0_boxOk 4 ⟨767, 775, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_19 :
    ltS1rem0_boxOk 4 ⟨775, 783, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_20 :
    ltS1rem0_boxOk 4 ⟨783, 791, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_21 :
    ltS1rem0_boxOk 4 ⟨791, 799, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_22 :
    ltS1rem0_boxOk 4 ⟨799, 807, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_23 :
    ltS1rem0_boxOk 4 ⟨807, 815, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_24 :
    ltS1rem0_boxOk 4 ⟨815, 823, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_25 :
    ltS1rem0_boxOk 4 ⟨823, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_26 :
    ltS1rem0_boxOk 4 ⟨831, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_27 :
    ltS1rem0_boxOk 4 ⟨839, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_28 :
    ltS1rem0_boxOk 4 ⟨847, 855, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_29 :
    ltS1rem0_boxOk 4 ⟨855, 859, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_30 :
    ltS1rem0_boxOk 4 ⟨859, 863, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_31 :
    ltS1rem0_boxOk 4 ⟨863, 867, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_32 :
    ltS1rem0_boxOk 4 ⟨867, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_33 :
    ltS1rem0_boxOk 4 ⟨871, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_34 :
    ltS1rem0_boxOk 4 ⟨875, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_35 :
    ltS1rem0_boxOk 4 ⟨879, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_36 :
    ltS1rem0_boxOk 4 ⟨883, 887, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_37 :
    ltS1rem0_boxOk 4 ⟨887, 891, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_38 :
    ltS1rem0_boxOk 4 ⟨891, 895, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_39 :
    ltS1rem0_boxOk 4 ⟨895, 899, 128, 27, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_40 :
    ltS1rem0_boxOk 4 ⟨899, 901, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_41 :
    ltS1rem0_boxOk 4 ⟨901, 903, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_42 :
    ltS1rem0_boxOk 4 ⟨903, 905, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_43 :
    ltS1rem0_boxOk 4 ⟨905, 907, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_44 :
    ltS1rem0_boxOk 4 ⟨907, 909, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_45 :
    ltS1rem0_boxOk 4 ⟨909, 911, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_46 :
    ltS1rem0_boxOk 4 ⟨911, 913, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_47 :
    ltS1rem0_boxOk 4 ⟨913, 915, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_48 :
    ltS1rem0_boxOk 4 ⟨915, 917, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_49 :
    ltS1rem0_boxOk 4 ⟨917, 919, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_50 :
    ltS1rem0_boxOk 4 ⟨919, 921, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_51 :
    ltS1rem0_boxOk 4 ⟨921, 923, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_52 :
    ltS1rem0_boxOk 4 ⟨923, 925, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_53 :
    ltS1rem0_boxOk 4 ⟨925, 929, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_54 :
    ltS1rem0_boxOk 4 ⟨929, 933, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_55 :
    ltS1rem0_boxOk 4 ⟨933, 937, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_56 :
    ltS1rem0_boxOk 4 ⟨937, 941, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_57 :
    ltS1rem0_boxOk 4 ⟨941, 945, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_58 :
    ltS1rem0_boxOk 4 ⟨945, 949, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_59 :
    ltS1rem0_boxOk 4 ⟨949, 953, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_60 :
    ltS1rem0_boxOk 4 ⟨953, 957, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_61 :
    ltS1rem0_boxOk 4 ⟨957, 961, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_62 :
    ltS1rem0_boxOk 4 ⟨961, 965, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_63 :
    ltS1rem0_boxOk 4 ⟨965, 973, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_64 :
    ltS1rem0_boxOk 4 ⟨973, 981, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_65 :
    ltS1rem0_boxOk 4 ⟨981, 989, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_66 :
    ltS1rem0_boxOk 4 ⟨989, 997, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_67 :
    ltS1rem0_boxOk 4 ⟨997, 1005, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_68 :
    ltS1rem0_boxOk 4 ⟨1005, 1013, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_69 :
    ltS1rem0_boxOk 4 ⟨1013, 1021, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_70 :
    ltS1rem0_boxOk 4 ⟨1021, 1029, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_71 :
    ltS1rem0_boxOk 4 ⟨1029, 1037, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_72 :
    ltS1rem0_boxOk 4 ⟨1037, 1045, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_73 :
    ltS1rem0_boxOk 4 ⟨1045, 1053, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_74 :
    ltS1rem0_boxOk 4 ⟨1053, 1061, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_75 :
    ltS1rem0_boxOk 4 ⟨1061, 1077, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_76 :
    ltS1rem0_boxOk 4 ⟨1077, 1093, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_77 :
    ltS1rem0_boxOk 4 ⟨1093, 1109, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_78 :
    ltS1rem0_boxOk 4 ⟨1109, 1125, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_79 :
    ltS1rem0_boxOk 4 ⟨1125, 1141, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_80 :
    ltS1rem0_boxOk 4 ⟨1141, 1157, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_81 :
    ltS1rem0_boxOk 4 ⟨1157, 1173, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_82 :
    ltS1rem0_boxOk 4 ⟨1173, 1189, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_83 :
    ltS1rem0_boxOk 4 ⟨1189, 1205, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_84 :
    ltS1rem0_boxOk 4 ⟨1205, 1221, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_85 :
    ltS1rem0_boxOk 4 ⟨1221, 1237, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_86 :
    ltS1rem0_boxOk 4 ⟨1237, 1253, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_87 :
    ltS1rem0_boxOk 4 ⟨1253, 1269, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_88 :
    ltS1rem0_boxOk 4 ⟨1269, 1285, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_89 :
    ltS1rem0_boxOk 4 ⟨1285, 1301, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_90 :
    ltS1rem0_boxOk 4 ⟨1301, 1333, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_91 :
    ltS1rem0_boxOk 4 ⟨1333, 1365, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_92 :
    ltS1rem0_boxOk 4 ⟨1365, 1397, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_93 :
    ltS1rem0_boxOk 4 ⟨1397, 1429, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_94 :
    ltS1rem0_boxOk 4 ⟨1429, 1461, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_95 :
    ltS1rem0_boxOk 4 ⟨1461, 1493, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_96 :
    ltS1rem0_boxOk 4 ⟨1493, 1525, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_97 :
    ltS1rem0_boxOk 4 ⟨1525, 1557, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_98 :
    ltS1rem0_boxOk 4 ⟨1557, 1589, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_99 :
    ltS1rem0_boxOk 4 ⟨1589, 1621, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_100 :
    ltS1rem0_boxOk 4 ⟨1621, 1653, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_101 :
    ltS1rem0_boxOk 4 ⟨1653, 1685, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_102 :
    ltS1rem0_boxOk 4 ⟨1685, 1717, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_103 :
    ltS1rem0_boxOk 4 ⟨1717, 1749, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_104 :
    ltS1rem0_boxOk 4 ⟨1749, 1781, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_105 :
    ltS1rem0_boxOk 4 ⟨1781, 1845, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_106 :
    ltS1rem0_boxOk 4 ⟨1845, 1909, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_107 :
    ltS1rem0_boxOk 4 ⟨1909, 1973, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_108 :
    ltS1rem0_boxOk 4 ⟨1973, 2037, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_109 :
    ltS1rem0_boxOk 4 ⟨2037, 2101, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_110 :
    ltS1rem0_boxOk 4 ⟨2101, 2165, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_111 :
    ltS1rem0_boxOk 4 ⟨2165, 2229, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_112 :
    ltS1rem0_boxOk 4 ⟨2229, 2293, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_113 :
    ltS1rem0_boxOk 4 ⟨2293, 2357, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_114 :
    ltS1rem0_boxOk 4 ⟨2357, 2421, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_115 :
    ltS1rem0_boxOk 4 ⟨2421, 2485, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_116 :
    ltS1rem0_boxOk 4 ⟨2485, 2549, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_117 :
    ltS1rem0_boxOk 4 ⟨2549, 2677, 128, 21, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_118 :
    ltS1rem0_boxOk 4 ⟨2677, 2805, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_119 :
    ltS1rem0_boxOk 4 ⟨2805, 2933, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_120 :
    ltS1rem0_boxOk 4 ⟨2933, 3061, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_121 :
    ltS1rem0_boxOk 4 ⟨3061, 3189, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_122 :
    ltS1rem0_boxOk 4 ⟨3189, 3317, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_123 :
    ltS1rem0_boxOk 4 ⟨3317, 3445, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_124 :
    ltS1rem0_boxOk 4 ⟨3445, 3573, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_125 :
    ltS1rem0_boxOk 4 ⟨3573, 3701, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_126 :
    ltS1rem0_boxOk 4 ⟨3701, 3829, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_127 :
    ltS1rem0_boxOk 4 ⟨3829, 4085, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_128 :
    ltS1rem0_boxOk 4 ⟨4085, 4341, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_129 :
    ltS1rem0_boxOk 4 ⟨4341, 4597, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_130 :
    ltS1rem0_boxOk 4 ⟨4597, 4853, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_131 :
    ltS1rem0_boxOk 4 ⟨4853, 5109, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_132 :
    ltS1rem0_boxOk 4 ⟨5109, 5365, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_133 :
    ltS1rem0_boxOk 4 ⟨5365, 5621, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_134 :
    ltS1rem0_boxOk 4 ⟨5621, 5877, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_135 :
    ltS1rem0_boxOk 4 ⟨5877, 6133, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_136 :
    ltS1rem0_boxOk 4 ⟨6133, 6389, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_137 :
    ltS1rem0_boxOk 4 ⟨6389, 6901, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_138 :
    ltS1rem0_boxOk 4 ⟨13802, 14581, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_139 :
    ltS1rem0_boxOk 4 ⟨14581, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem0_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      4 60 1
      953 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      4 60 1
      5 1 (ltS1rem0_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_59 <|
  hr
private theorem ltS1rem0_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      4 60 1
      2933 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      4 60 1
      953 128 (ltS1rem0_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_119 <|
  hr
private theorem ltS1rem0_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      4 60 1
      2933 128 ltS1rem0_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem0_sp4_139 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem0_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem0_m11 ltS1rem0_m11Col ltS1rem0_hsI
      4 60 1
      5 1 ltS1rem0_sp4_boxes = true :=
  ltS1rem0_sp4_ok_s0 <|
  ltS1rem0_sp4_ok_s1 <|
  ltS1rem0_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
