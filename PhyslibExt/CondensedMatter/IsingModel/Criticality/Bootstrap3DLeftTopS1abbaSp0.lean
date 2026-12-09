/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1abbaCore

/-!
# Single Spin Chunk 0 for `[0.501125, 0.5013125] (Δ_ε ≥ 1.0899)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1abba` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1abba_sp2_0 :
    ltS1abba_boxOk 2 ⟨384, 385, 128, 19, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_1 :
    ltS1abba_boxOk 2 ⟨385, 387, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_2 :
    ltS1abba_boxOk 2 ⟨387, 391, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_3 :
    ltS1abba_boxOk 2 ⟨391, 399, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_4 :
    ltS1abba_boxOk 2 ⟨399, 407, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_5 :
    ltS1abba_boxOk 2 ⟨407, 415, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_6 :
    ltS1abba_boxOk 2 ⟨415, 423, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_7 :
    ltS1abba_boxOk 2 ⟨423, 431, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_8 :
    ltS1abba_boxOk 2 ⟨431, 439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_9 :
    ltS1abba_boxOk 2 ⟨439, 447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_10 :
    ltS1abba_boxOk 2 ⟨447, 455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_11 :
    ltS1abba_boxOk 2 ⟨455, 471, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_12 :
    ltS1abba_boxOk 2 ⟨471, 487, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_13 :
    ltS1abba_boxOk 2 ⟨487, 503, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_14 :
    ltS1abba_boxOk 2 ⟨503, 519, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_15 :
    ltS1abba_boxOk 2 ⟨519, 535, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_16 :
    ltS1abba_boxOk 2 ⟨535, 551, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_17 :
    ltS1abba_boxOk 2 ⟨551, 567, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_18 :
    ltS1abba_boxOk 2 ⟨567, 583, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_19 :
    ltS1abba_boxOk 2 ⟨583, 599, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_20 :
    ltS1abba_boxOk 2 ⟨599, 607, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_21 :
    ltS1abba_boxOk 2 ⟨607, 615, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_22 :
    ltS1abba_boxOk 2 ⟨615, 623, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_23 :
    ltS1abba_boxOk 2 ⟨623, 631, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_24 :
    ltS1abba_boxOk 2 ⟨631, 639, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_25 :
    ltS1abba_boxOk 2 ⟨639, 647, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_26 :
    ltS1abba_boxOk 2 ⟨647, 655, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_27 :
    ltS1abba_boxOk 2 ⟨655, 663, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_28 :
    ltS1abba_boxOk 2 ⟨663, 671, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_29 :
    ltS1abba_boxOk 2 ⟨671, 679, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_30 :
    ltS1abba_boxOk 2 ⟨679, 687, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_31 :
    ltS1abba_boxOk 2 ⟨687, 695, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_32 :
    ltS1abba_boxOk 2 ⟨695, 703, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_33 :
    ltS1abba_boxOk 2 ⟨703, 711, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_34 :
    ltS1abba_boxOk 2 ⟨711, 719, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_35 :
    ltS1abba_boxOk 2 ⟨719, 727, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_36 :
    ltS1abba_boxOk 2 ⟨727, 735, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_37 :
    ltS1abba_boxOk 2 ⟨735, 743, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_38 :
    ltS1abba_boxOk 2 ⟨743, 747, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_39 :
    ltS1abba_boxOk 2 ⟨747, 751, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_40 :
    ltS1abba_boxOk 2 ⟨751, 755, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_41 :
    ltS1abba_boxOk 2 ⟨755, 759, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_42 :
    ltS1abba_boxOk 2 ⟨759, 763, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_43 :
    ltS1abba_boxOk 2 ⟨763, 767, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_44 :
    ltS1abba_boxOk 2 ⟨767, 771, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_45 :
    ltS1abba_boxOk 2 ⟨771, 775, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_46 :
    ltS1abba_boxOk 2 ⟨775, 779, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_47 :
    ltS1abba_boxOk 2 ⟨779, 781, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_48 :
    ltS1abba_boxOk 2 ⟨781, 783, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_49 :
    ltS1abba_boxOk 2 ⟨783, 785, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_50 :
    ltS1abba_boxOk 2 ⟨785, 787, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_51 :
    ltS1abba_boxOk 2 ⟨787, 789, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_52 :
    ltS1abba_boxOk 2 ⟨789, 791, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_53 :
    ltS1abba_boxOk 2 ⟨791, 793, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_54 :
    ltS1abba_boxOk 2 ⟨793, 795, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_55 :
    ltS1abba_boxOk 2 ⟨795, 797, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_56 :
    ltS1abba_boxOk 2 ⟨797, 799, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_57 :
    ltS1abba_boxOk 2 ⟨799, 801, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_58 :
    ltS1abba_boxOk 2 ⟨801, 803, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_59 :
    ltS1abba_boxOk 2 ⟨803, 805, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_60 :
    ltS1abba_boxOk 2 ⟨805, 807, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_61 :
    ltS1abba_boxOk 2 ⟨807, 809, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_62 :
    ltS1abba_boxOk 2 ⟨809, 811, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_63 :
    ltS1abba_boxOk 2 ⟨811, 813, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_64 :
    ltS1abba_boxOk 2 ⟨813, 815, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_65 :
    ltS1abba_boxOk 2 ⟨815, 819, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_66 :
    ltS1abba_boxOk 2 ⟨819, 823, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_67 :
    ltS1abba_boxOk 2 ⟨823, 827, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_68 :
    ltS1abba_boxOk 2 ⟨827, 831, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_69 :
    ltS1abba_boxOk 2 ⟨831, 835, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_70 :
    ltS1abba_boxOk 2 ⟨835, 839, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_71 :
    ltS1abba_boxOk 2 ⟨839, 843, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_72 :
    ltS1abba_boxOk 2 ⟨843, 847, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_73 :
    ltS1abba_boxOk 2 ⟨847, 851, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_74 :
    ltS1abba_boxOk 2 ⟨851, 859, 128, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_75 :
    ltS1abba_boxOk 2 ⟨859, 867, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_76 :
    ltS1abba_boxOk 2 ⟨867, 875, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_77 :
    ltS1abba_boxOk 2 ⟨875, 883, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_78 :
    ltS1abba_boxOk 2 ⟨883, 891, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_79 :
    ltS1abba_boxOk 2 ⟨891, 899, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_80 :
    ltS1abba_boxOk 2 ⟨899, 907, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_81 :
    ltS1abba_boxOk 2 ⟨907, 915, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_82 :
    ltS1abba_boxOk 2 ⟨915, 923, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_83 :
    ltS1abba_boxOk 2 ⟨923, 931, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_84 :
    ltS1abba_boxOk 2 ⟨931, 939, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_85 :
    ltS1abba_boxOk 2 ⟨939, 947, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_86 :
    ltS1abba_boxOk 2 ⟨947, 955, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_87 :
    ltS1abba_boxOk 2 ⟨955, 971, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_88 :
    ltS1abba_boxOk 2 ⟨971, 987, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_89 :
    ltS1abba_boxOk 2 ⟨987, 1003, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_90 :
    ltS1abba_boxOk 2 ⟨1003, 1019, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_91 :
    ltS1abba_boxOk 2 ⟨1019, 1035, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_92 :
    ltS1abba_boxOk 2 ⟨1035, 1051, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_93 :
    ltS1abba_boxOk 2 ⟨1051, 1067, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_94 :
    ltS1abba_boxOk 2 ⟨1067, 1083, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_95 :
    ltS1abba_boxOk 2 ⟨1083, 1099, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_96 :
    ltS1abba_boxOk 2 ⟨1099, 1115, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_97 :
    ltS1abba_boxOk 2 ⟨1115, 1131, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_98 :
    ltS1abba_boxOk 2 ⟨1131, 1147, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_99 :
    ltS1abba_boxOk 2 ⟨1147, 1163, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_100 :
    ltS1abba_boxOk 2 ⟨1163, 1179, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_101 :
    ltS1abba_boxOk 2 ⟨1179, 1195, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_102 :
    ltS1abba_boxOk 2 ⟨1195, 1211, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_103 :
    ltS1abba_boxOk 2 ⟨1211, 1243, 128, 16, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_104 :
    ltS1abba_boxOk 2 ⟨1243, 1275, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_105 :
    ltS1abba_boxOk 2 ⟨1275, 1307, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_106 :
    ltS1abba_boxOk 2 ⟨1307, 1339, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_107 :
    ltS1abba_boxOk 2 ⟨1339, 1371, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_108 :
    ltS1abba_boxOk 2 ⟨1371, 1403, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_109 :
    ltS1abba_boxOk 2 ⟨1403, 1435, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_110 :
    ltS1abba_boxOk 2 ⟨1435, 1467, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_111 :
    ltS1abba_boxOk 2 ⟨1467, 1499, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_112 :
    ltS1abba_boxOk 2 ⟨1499, 1531, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_113 :
    ltS1abba_boxOk 2 ⟨1531, 1563, 128, 15, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_114 :
    ltS1abba_boxOk 2 ⟨1563, 1595, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_115 :
    ltS1abba_boxOk 2 ⟨1595, 1627, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_116 :
    ltS1abba_boxOk 2 ⟨1627, 1659, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_117 :
    ltS1abba_boxOk 2 ⟨1659, 1691, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_118 :
    ltS1abba_boxOk 2 ⟨1691, 1723, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_119 :
    ltS1abba_boxOk 2 ⟨1723, 1755, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_120 :
    ltS1abba_boxOk 2 ⟨1755, 1819, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_121 :
    ltS1abba_boxOk 2 ⟨1819, 1883, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_122 :
    ltS1abba_boxOk 2 ⟨1883, 1947, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_123 :
    ltS1abba_boxOk 2 ⟨1947, 2011, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_124 :
    ltS1abba_boxOk 2 ⟨2011, 2075, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_125 :
    ltS1abba_boxOk 2 ⟨2075, 2139, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_126 :
    ltS1abba_boxOk 2 ⟨2139, 2203, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_127 :
    ltS1abba_boxOk 2 ⟨2203, 2267, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_128 :
    ltS1abba_boxOk 2 ⟨2267, 2331, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_129 :
    ltS1abba_boxOk 2 ⟨2331, 2395, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_130 :
    ltS1abba_boxOk 2 ⟨2395, 2459, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_131 :
    ltS1abba_boxOk 2 ⟨2459, 2523, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_132 :
    ltS1abba_boxOk 2 ⟨2523, 2651, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_133 :
    ltS1abba_boxOk 2 ⟨2651, 2779, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_134 :
    ltS1abba_boxOk 2 ⟨2779, 2907, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_135 :
    ltS1abba_boxOk 2 ⟨2907, 3035, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_136 :
    ltS1abba_boxOk 2 ⟨3035, 3163, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_137 :
    ltS1abba_boxOk 2 ⟨3163, 3291, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_138 :
    ltS1abba_boxOk 2 ⟨3291, 3419, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_139 :
    ltS1abba_boxOk 2 ⟨3419, 3547, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_140 :
    ltS1abba_boxOk 2 ⟨3547, 3675, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_141 :
    ltS1abba_boxOk 2 ⟨3675, 3803, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_142 :
    ltS1abba_boxOk 2 ⟨3803, 3931, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_143 :
    ltS1abba_boxOk 2 ⟨3931, 4187, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_144 :
    ltS1abba_boxOk 2 ⟨4187, 4443, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_145 :
    ltS1abba_boxOk 2 ⟨4443, 4699, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_146 :
    ltS1abba_boxOk 2 ⟨9398, 9819, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_147 :
    ltS1abba_boxOk 2 ⟨9819, 10240, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1abba_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      2 40 1
      805 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      2 40 1
      3 1 (ltS1abba_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_59 <|
  hr
private theorem ltS1abba_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      2 40 1
      1755 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      2 40 1
      805 128 (ltS1abba_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_119 <|
  hr
private theorem ltS1abba_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      2 40 1
      1755 128 ltS1abba_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1abba_sp2_147 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1abba_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1abba_m11 ltS1abba_m11Col ltS1abba_hsI
      2 40 1
      3 1 ltS1abba_sp2_boxes = true :=
  ltS1abba_sp2_ok_s0 <|
  ltS1abba_sp2_ok_s1 <|
  ltS1abba_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
