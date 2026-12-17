/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS30Core

/-!
# Single Spin Chunk 1 for `[0.5060, 0.5075] x [1.27, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `ltS30` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS30_sp4_0 :
    ltS30_boxOk 4 ⟨640, 641, 128, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_1 :
    ltS30_boxOk 4 ⟨641, 642, 128, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_2 :
    ltS30_boxOk 4 ⟨642, 643, 128, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_3 :
    ltS30_boxOk 4 ⟨643, 644, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_4 :
    ltS30_boxOk 4 ⟨644, 645, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_5 :
    ltS30_boxOk 4 ⟨645, 647, 128, 34, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_6 :
    ltS30_boxOk 4 ⟨647, 649, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_7 :
    ltS30_boxOk 4 ⟨649, 651, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_8 :
    ltS30_boxOk 4 ⟨651, 653, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_9 :
    ltS30_boxOk 4 ⟨653, 655, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_10 :
    ltS30_boxOk 4 ⟨655, 659, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_11 :
    ltS30_boxOk 4 ⟨659, 663, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_12 :
    ltS30_boxOk 4 ⟨663, 667, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_13 :
    ltS30_boxOk 4 ⟨667, 671, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_14 :
    ltS30_boxOk 4 ⟨671, 675, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_15 :
    ltS30_boxOk 4 ⟨675, 679, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_16 :
    ltS30_boxOk 4 ⟨679, 683, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_17 :
    ltS30_boxOk 4 ⟨683, 691, 128, 34, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_18 :
    ltS30_boxOk 4 ⟨691, 699, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_19 :
    ltS30_boxOk 4 ⟨699, 707, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_20 :
    ltS30_boxOk 4 ⟨707, 715, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_21 :
    ltS30_boxOk 4 ⟨715, 723, 128, 34, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_22 :
    ltS30_boxOk 4 ⟨723, 731, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_23 :
    ltS30_boxOk 4 ⟨731, 739, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_24 :
    ltS30_boxOk 4 ⟨739, 747, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_25 :
    ltS30_boxOk 4 ⟨747, 755, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_26 :
    ltS30_boxOk 4 ⟨755, 763, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_27 :
    ltS30_boxOk 4 ⟨763, 771, 128, 34, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_28 :
    ltS30_boxOk 4 ⟨771, 779, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_29 :
    ltS30_boxOk 4 ⟨779, 787, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_30 :
    ltS30_boxOk 4 ⟨787, 795, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_31 :
    ltS30_boxOk 4 ⟨795, 803, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_32 :
    ltS30_boxOk 4 ⟨803, 811, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_33 :
    ltS30_boxOk 4 ⟨811, 819, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_34 :
    ltS30_boxOk 4 ⟨819, 827, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_35 :
    ltS30_boxOk 4 ⟨827, 835, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_36 :
    ltS30_boxOk 4 ⟨835, 843, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_37 :
    ltS30_boxOk 4 ⟨843, 851, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_38 :
    ltS30_boxOk 4 ⟨851, 859, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_39 :
    ltS30_boxOk 4 ⟨859, 867, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_40 :
    ltS30_boxOk 4 ⟨867, 875, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_41 :
    ltS30_boxOk 4 ⟨875, 883, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_42 :
    ltS30_boxOk 4 ⟨883, 891, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_43 :
    ltS30_boxOk 4 ⟨891, 899, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_44 :
    ltS30_boxOk 4 ⟨899, 907, 128, 33, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_45 :
    ltS30_boxOk 4 ⟨907, 911, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_46 :
    ltS30_boxOk 4 ⟨911, 915, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_47 :
    ltS30_boxOk 4 ⟨915, 919, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_48 :
    ltS30_boxOk 4 ⟨919, 923, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_49 :
    ltS30_boxOk 4 ⟨923, 927, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_50 :
    ltS30_boxOk 4 ⟨927, 931, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_51 :
    ltS30_boxOk 4 ⟨931, 935, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_52 :
    ltS30_boxOk 4 ⟨935, 939, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_53 :
    ltS30_boxOk 4 ⟨939, 943, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_54 :
    ltS30_boxOk 4 ⟨943, 947, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_55 :
    ltS30_boxOk 4 ⟨947, 951, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_56 :
    ltS30_boxOk 4 ⟨951, 955, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_57 :
    ltS30_boxOk 4 ⟨955, 959, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_58 :
    ltS30_boxOk 4 ⟨959, 963, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_59 :
    ltS30_boxOk 4 ⟨963, 967, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_60 :
    ltS30_boxOk 4 ⟨967, 971, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_61 :
    ltS30_boxOk 4 ⟨971, 975, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_62 :
    ltS30_boxOk 4 ⟨975, 979, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_63 :
    ltS30_boxOk 4 ⟨979, 983, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_64 :
    ltS30_boxOk 4 ⟨983, 991, 128, 33, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_65 :
    ltS30_boxOk 4 ⟨991, 999, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_66 :
    ltS30_boxOk 4 ⟨999, 1007, 128, 33, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_67 :
    ltS30_boxOk 4 ⟨1007, 1015, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_68 :
    ltS30_boxOk 4 ⟨1015, 1023, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_69 :
    ltS30_boxOk 4 ⟨1023, 1031, 128, 33, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_70 :
    ltS30_boxOk 4 ⟨1031, 1039, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_71 :
    ltS30_boxOk 4 ⟨1039, 1047, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_72 :
    ltS30_boxOk 4 ⟨1047, 1063, 128, 32, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_73 :
    ltS30_boxOk 4 ⟨1063, 1079, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_74 :
    ltS30_boxOk 4 ⟨1079, 1095, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_75 :
    ltS30_boxOk 4 ⟨1095, 1111, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_76 :
    ltS30_boxOk 4 ⟨1111, 1127, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_77 :
    ltS30_boxOk 4 ⟨1127, 1143, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_78 :
    ltS30_boxOk 4 ⟨1143, 1159, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_79 :
    ltS30_boxOk 4 ⟨1159, 1175, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_80 :
    ltS30_boxOk 4 ⟨1175, 1191, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_81 :
    ltS30_boxOk 4 ⟨1191, 1223, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_82 :
    ltS30_boxOk 4 ⟨1223, 1255, 128, 32, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_83 :
    ltS30_boxOk 4 ⟨1255, 1287, 128, 32, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_84 :
    ltS30_boxOk 4 ⟨1287, 1319, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_85 :
    ltS30_boxOk 4 ⟨1319, 1351, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_86 :
    ltS30_boxOk 4 ⟨1351, 1383, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_87 :
    ltS30_boxOk 4 ⟨1383, 1415, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_88 :
    ltS30_boxOk 4 ⟨1415, 1447, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_89 :
    ltS30_boxOk 4 ⟨1447, 1479, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_90 :
    ltS30_boxOk 4 ⟨1479, 1511, 128, 31, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_91 :
    ltS30_boxOk 4 ⟨1511, 1575, 128, 31, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_92 :
    ltS30_boxOk 4 ⟨1575, 1639, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_93 :
    ltS30_boxOk 4 ⟨1639, 1703, 128, 30, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_94 :
    ltS30_boxOk 4 ⟨1703, 1767, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_95 :
    ltS30_boxOk 4 ⟨1767, 1831, 128, 30, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_96 :
    ltS30_boxOk 4 ⟨1831, 1895, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_97 :
    ltS30_boxOk 4 ⟨1895, 1959, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_98 :
    ltS30_boxOk 4 ⟨1959, 2023, 128, 29, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_99 :
    ltS30_boxOk 4 ⟨2023, 2087, 128, 29, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_100 :
    ltS30_boxOk 4 ⟨2087, 2151, 128, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_101 :
    ltS30_boxOk 4 ⟨2151, 2215, 128, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_102 :
    ltS30_boxOk 4 ⟨2215, 2279, 128, 28, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_103 :
    ltS30_boxOk 4 ⟨2279, 2407, 128, 28, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_104 :
    ltS30_boxOk 4 ⟨2407, 2535, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_105 :
    ltS30_boxOk 4 ⟨2535, 2663, 128, 27, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_106 :
    ltS30_boxOk 4 ⟨2663, 2791, 128, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_107 :
    ltS30_boxOk 4 ⟨2791, 2919, 128, 26, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_108 :
    ltS30_boxOk 4 ⟨2919, 3047, 128, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_109 :
    ltS30_boxOk 4 ⟨3047, 3175, 128, 25, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_110 :
    ltS30_boxOk 4 ⟨3175, 3303, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_111 :
    ltS30_boxOk 4 ⟨3303, 3431, 128, 24, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_112 :
    ltS30_boxOk 4 ⟨3431, 3559, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_113 :
    ltS30_boxOk 4 ⟨3559, 3687, 128, 23, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_114 :
    ltS30_boxOk 4 ⟨3687, 3815, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_115 :
    ltS30_boxOk 4 ⟨3815, 3943, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_116 :
    ltS30_boxOk 4 ⟨3943, 4199, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_117 :
    ltS30_boxOk 4 ⟨4199, 4455, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_118 :
    ltS30_boxOk 4 ⟨4455, 4711, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_119 :
    ltS30_boxOk 4 ⟨4711, 4967, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_120 :
    ltS30_boxOk 4 ⟨4967, 5223, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_121 :
    ltS30_boxOk 4 ⟨5223, 5479, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_122 :
    ltS30_boxOk 4 ⟨5479, 5735, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_123 :
    ltS30_boxOk 4 ⟨5735, 5991, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_124 :
    ltS30_boxOk 4 ⟨5991, 6247, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_125 :
    ltS30_boxOk 4 ⟨6247, 6503, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_126 :
    ltS30_boxOk 4 ⟨6503, 6759, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_127 :
    ltS30_boxOk 4 ⟨6759, 7015, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_128 :
    ltS30_boxOk 4 ⟨7015, 7271, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_129 :
    ltS30_boxOk 4 ⟨7271, 7783, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_130 :
    ltS30_boxOk 4 ⟨7783, 8295, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_131 :
    ltS30_boxOk 4 ⟨16590, 17511, 256, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_132 :
    ltS30_boxOk 4 ⟨17511, 18432, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS30_sp4_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      4 72 1
      967 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      4 72 1
      5 1 (ltS30_sp4_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_59 <|
  hr
private theorem ltS30_sp4_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      4 72 1
      4967 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      4 72 1
      967 128 (ltS30_sp4_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_119 <|
  hr
private theorem ltS30_sp4_ok_last :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      4 72 1
      4967 128 ltS30_sp4_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS30_sp4_132 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS30_sp4_ok :
    checkSingleSpinBoxesFast s35_scale 11 s35_sqrt2I
      ltS30_m11 ltS30_m11Col ltS30_hsI
      4 72 1
      5 1 ltS30_sp4_boxes = true :=
  ltS30_sp4_ok_s0 <|
  ltS30_sp4_ok_s1 <|
  ltS30_sp4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
