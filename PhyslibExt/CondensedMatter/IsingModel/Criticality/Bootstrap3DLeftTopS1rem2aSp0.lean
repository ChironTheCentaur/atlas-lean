/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1rem2aCore

/-!
# Single Spin Chunk 0 for `[0.502625, 0.5028125] x [1.15, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1rem2a` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1rem2a_sp2_0 :
    ltS1rem2a_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_1 :
    ltS1rem2a_boxOk 2 ⟨385, 387, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_2 :
    ltS1rem2a_boxOk 2 ⟨387, 391, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_3 :
    ltS1rem2a_boxOk 2 ⟨391, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_4 :
    ltS1rem2a_boxOk 2 ⟨399, 407, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_5 :
    ltS1rem2a_boxOk 2 ⟨407, 415, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_6 :
    ltS1rem2a_boxOk 2 ⟨415, 423, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_7 :
    ltS1rem2a_boxOk 2 ⟨423, 439, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_8 :
    ltS1rem2a_boxOk 2 ⟨439, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_9 :
    ltS1rem2a_boxOk 2 ⟨455, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_10 :
    ltS1rem2a_boxOk 2 ⟨471, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_11 :
    ltS1rem2a_boxOk 2 ⟨487, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_12 :
    ltS1rem2a_boxOk 2 ⟨503, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_13 :
    ltS1rem2a_boxOk 2 ⟨519, 535, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_14 :
    ltS1rem2a_boxOk 2 ⟨535, 551, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_15 :
    ltS1rem2a_boxOk 2 ⟨551, 567, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_16 :
    ltS1rem2a_boxOk 2 ⟨567, 583, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_17 :
    ltS1rem2a_boxOk 2 ⟨583, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_18 :
    ltS1rem2a_boxOk 2 ⟨599, 615, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_19 :
    ltS1rem2a_boxOk 2 ⟨615, 631, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_20 :
    ltS1rem2a_boxOk 2 ⟨631, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_21 :
    ltS1rem2a_boxOk 2 ⟨647, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_22 :
    ltS1rem2a_boxOk 2 ⟨663, 671, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_23 :
    ltS1rem2a_boxOk 2 ⟨671, 679, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_24 :
    ltS1rem2a_boxOk 2 ⟨679, 687, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_25 :
    ltS1rem2a_boxOk 2 ⟨687, 695, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_26 :
    ltS1rem2a_boxOk 2 ⟨695, 703, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_27 :
    ltS1rem2a_boxOk 2 ⟨703, 711, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_28 :
    ltS1rem2a_boxOk 2 ⟨711, 719, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_29 :
    ltS1rem2a_boxOk 2 ⟨719, 727, 128, 28, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_30 :
    ltS1rem2a_boxOk 2 ⟨727, 735, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_31 :
    ltS1rem2a_boxOk 2 ⟨735, 743, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_32 :
    ltS1rem2a_boxOk 2 ⟨743, 751, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_33 :
    ltS1rem2a_boxOk 2 ⟨751, 759, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_34 :
    ltS1rem2a_boxOk 2 ⟨759, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_35 :
    ltS1rem2a_boxOk 2 ⟨767, 771, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_36 :
    ltS1rem2a_boxOk 2 ⟨771, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_37 :
    ltS1rem2a_boxOk 2 ⟨775, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_38 :
    ltS1rem2a_boxOk 2 ⟨779, 783, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_39 :
    ltS1rem2a_boxOk 2 ⟨783, 787, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_40 :
    ltS1rem2a_boxOk 2 ⟨787, 791, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_41 :
    ltS1rem2a_boxOk 2 ⟨791, 795, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_42 :
    ltS1rem2a_boxOk 2 ⟨795, 799, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_43 :
    ltS1rem2a_boxOk 2 ⟨799, 803, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_44 :
    ltS1rem2a_boxOk 2 ⟨803, 807, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_45 :
    ltS1rem2a_boxOk 2 ⟨807, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_46 :
    ltS1rem2a_boxOk 2 ⟨811, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_47 :
    ltS1rem2a_boxOk 2 ⟨815, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_48 :
    ltS1rem2a_boxOk 2 ⟨819, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_49 :
    ltS1rem2a_boxOk 2 ⟨823, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_50 :
    ltS1rem2a_boxOk 2 ⟨827, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_51 :
    ltS1rem2a_boxOk 2 ⟨831, 835, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_52 :
    ltS1rem2a_boxOk 2 ⟨835, 839, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_53 :
    ltS1rem2a_boxOk 2 ⟨839, 843, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_54 :
    ltS1rem2a_boxOk 2 ⟨843, 851, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_55 :
    ltS1rem2a_boxOk 2 ⟨851, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_56 :
    ltS1rem2a_boxOk 2 ⟨859, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_57 :
    ltS1rem2a_boxOk 2 ⟨867, 875, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_58 :
    ltS1rem2a_boxOk 2 ⟨875, 883, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_59 :
    ltS1rem2a_boxOk 2 ⟨883, 891, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_60 :
    ltS1rem2a_boxOk 2 ⟨891, 899, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_61 :
    ltS1rem2a_boxOk 2 ⟨899, 907, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_62 :
    ltS1rem2a_boxOk 2 ⟨907, 915, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_63 :
    ltS1rem2a_boxOk 2 ⟨915, 923, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_64 :
    ltS1rem2a_boxOk 2 ⟨923, 931, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_65 :
    ltS1rem2a_boxOk 2 ⟨931, 939, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_66 :
    ltS1rem2a_boxOk 2 ⟨939, 955, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_67 :
    ltS1rem2a_boxOk 2 ⟨955, 971, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_68 :
    ltS1rem2a_boxOk 2 ⟨971, 987, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_69 :
    ltS1rem2a_boxOk 2 ⟨987, 1003, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_70 :
    ltS1rem2a_boxOk 2 ⟨1003, 1019, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_71 :
    ltS1rem2a_boxOk 2 ⟨1019, 1035, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_72 :
    ltS1rem2a_boxOk 2 ⟨1035, 1051, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_73 :
    ltS1rem2a_boxOk 2 ⟨1051, 1067, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_74 :
    ltS1rem2a_boxOk 2 ⟨1067, 1083, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_75 :
    ltS1rem2a_boxOk 2 ⟨1083, 1099, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_76 :
    ltS1rem2a_boxOk 2 ⟨1099, 1115, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_77 :
    ltS1rem2a_boxOk 2 ⟨1115, 1131, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_78 :
    ltS1rem2a_boxOk 2 ⟨1131, 1147, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_79 :
    ltS1rem2a_boxOk 2 ⟨1147, 1163, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_80 :
    ltS1rem2a_boxOk 2 ⟨1163, 1195, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_81 :
    ltS1rem2a_boxOk 2 ⟨1195, 1227, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_82 :
    ltS1rem2a_boxOk 2 ⟨1227, 1259, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_83 :
    ltS1rem2a_boxOk 2 ⟨1259, 1291, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_84 :
    ltS1rem2a_boxOk 2 ⟨1291, 1323, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_85 :
    ltS1rem2a_boxOk 2 ⟨1323, 1355, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_86 :
    ltS1rem2a_boxOk 2 ⟨1355, 1387, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_87 :
    ltS1rem2a_boxOk 2 ⟨1387, 1419, 128, 25, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_88 :
    ltS1rem2a_boxOk 2 ⟨1419, 1451, 128, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_89 :
    ltS1rem2a_boxOk 2 ⟨1451, 1483, 128, 25, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_90 :
    ltS1rem2a_boxOk 2 ⟨1483, 1515, 128, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_91 :
    ltS1rem2a_boxOk 2 ⟨1515, 1547, 128, 25, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_92 :
    ltS1rem2a_boxOk 2 ⟨1547, 1579, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_93 :
    ltS1rem2a_boxOk 2 ⟨1579, 1611, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_94 :
    ltS1rem2a_boxOk 2 ⟨1611, 1643, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_95 :
    ltS1rem2a_boxOk 2 ⟨1643, 1675, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_96 :
    ltS1rem2a_boxOk 2 ⟨1675, 1739, 128, 24, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_97 :
    ltS1rem2a_boxOk 2 ⟨1739, 1803, 128, 24, 5, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_98 :
    ltS1rem2a_boxOk 2 ⟨1803, 1867, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_99 :
    ltS1rem2a_boxOk 2 ⟨1867, 1931, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_100 :
    ltS1rem2a_boxOk 2 ⟨1931, 1995, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_101 :
    ltS1rem2a_boxOk 2 ⟨1995, 2059, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_102 :
    ltS1rem2a_boxOk 2 ⟨2059, 2123, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_103 :
    ltS1rem2a_boxOk 2 ⟨2123, 2187, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_104 :
    ltS1rem2a_boxOk 2 ⟨2187, 2251, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_105 :
    ltS1rem2a_boxOk 2 ⟨2251, 2315, 128, 22, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_106 :
    ltS1rem2a_boxOk 2 ⟨2315, 2379, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_107 :
    ltS1rem2a_boxOk 2 ⟨2379, 2443, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_108 :
    ltS1rem2a_boxOk 2 ⟨2443, 2507, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_109 :
    ltS1rem2a_boxOk 2 ⟨2507, 2635, 128, 21, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_110 :
    ltS1rem2a_boxOk 2 ⟨2635, 2763, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_111 :
    ltS1rem2a_boxOk 2 ⟨2763, 2891, 128, 20, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_112 :
    ltS1rem2a_boxOk 2 ⟨2891, 3019, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_113 :
    ltS1rem2a_boxOk 2 ⟨3019, 3147, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_114 :
    ltS1rem2a_boxOk 2 ⟨3147, 3275, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_115 :
    ltS1rem2a_boxOk 2 ⟨3275, 3403, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_116 :
    ltS1rem2a_boxOk 2 ⟨3403, 3531, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_117 :
    ltS1rem2a_boxOk 2 ⟨3531, 3659, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_118 :
    ltS1rem2a_boxOk 2 ⟨3659, 3787, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_119 :
    ltS1rem2a_boxOk 2 ⟨3787, 4043, 128, 16, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_120 :
    ltS1rem2a_boxOk 2 ⟨4043, 4299, 128, 15, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_121 :
    ltS1rem2a_boxOk 2 ⟨4299, 4555, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_122 :
    ltS1rem2a_boxOk 2 ⟨4555, 4811, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_123 :
    ltS1rem2a_boxOk 2 ⟨4811, 5067, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_124 :
    ltS1rem2a_boxOk 2 ⟨5067, 5323, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_125 :
    ltS1rem2a_boxOk 2 ⟨5323, 5579, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_126 :
    ltS1rem2a_boxOk 2 ⟨5579, 5835, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_127 :
    ltS1rem2a_boxOk 2 ⟨5835, 6091, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_128 :
    ltS1rem2a_boxOk 2 ⟨6091, 6347, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_129 :
    ltS1rem2a_boxOk 2 ⟨6347, 6859, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_130 :
    ltS1rem2a_boxOk 2 ⟨13718, 14539, 256, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_131 :
    ltS1rem2a_boxOk 2 ⟨14539, 15360, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1rem2a_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      2 60 1
      891 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      2 60 1
      3 1 (ltS1rem2a_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_59 <|
  hr
private theorem ltS1rem2a_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      2 60 1
      4043 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      2 60 1
      891 128 (ltS1rem2a_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_119 <|
  hr
private theorem ltS1rem2a_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      2 60 1
      4043 128 ltS1rem2a_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1rem2a_sp2_131 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1rem2a_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS1rem2a_m11 ltS1rem2a_m11Col ltS1rem2a_hsI
      2 60 1
      3 1 ltS1rem2a_sp2_boxes = true :=
  ltS1rem2a_sp2_ok_s0 <|
  ltS1rem2a_sp2_ok_s1 <|
  ltS1rem2a_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
