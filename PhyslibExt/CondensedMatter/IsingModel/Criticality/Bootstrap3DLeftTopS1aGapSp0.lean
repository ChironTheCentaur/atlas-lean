/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS1aGapCore

/-!
# Single Spin Chunk 0 for `[0.5005, 0.501125] (Δ_ε ≥ 1.0897)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS1aGap` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS1aGap_sp2_0 :
    ltS1aGap_boxOk 2 ⟨384, 385, 128, 19, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_1 :
    ltS1aGap_boxOk 2 ⟨385, 387, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_2 :
    ltS1aGap_boxOk 2 ⟨387, 391, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_3 :
    ltS1aGap_boxOk 2 ⟨391, 399, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_4 :
    ltS1aGap_boxOk 2 ⟨399, 407, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_5 :
    ltS1aGap_boxOk 2 ⟨407, 415, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_6 :
    ltS1aGap_boxOk 2 ⟨415, 423, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_7 :
    ltS1aGap_boxOk 2 ⟨423, 431, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_8 :
    ltS1aGap_boxOk 2 ⟨431, 439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_9 :
    ltS1aGap_boxOk 2 ⟨439, 447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_10 :
    ltS1aGap_boxOk 2 ⟨447, 455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_11 :
    ltS1aGap_boxOk 2 ⟨455, 471, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_12 :
    ltS1aGap_boxOk 2 ⟨471, 487, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_13 :
    ltS1aGap_boxOk 2 ⟨487, 503, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_14 :
    ltS1aGap_boxOk 2 ⟨503, 519, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_15 :
    ltS1aGap_boxOk 2 ⟨519, 535, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_16 :
    ltS1aGap_boxOk 2 ⟨535, 551, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_17 :
    ltS1aGap_boxOk 2 ⟨551, 567, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_18 :
    ltS1aGap_boxOk 2 ⟨567, 583, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_19 :
    ltS1aGap_boxOk 2 ⟨583, 599, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_20 :
    ltS1aGap_boxOk 2 ⟨599, 607, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_21 :
    ltS1aGap_boxOk 2 ⟨607, 615, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_22 :
    ltS1aGap_boxOk 2 ⟨615, 623, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_23 :
    ltS1aGap_boxOk 2 ⟨623, 631, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_24 :
    ltS1aGap_boxOk 2 ⟨631, 639, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_25 :
    ltS1aGap_boxOk 2 ⟨639, 647, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_26 :
    ltS1aGap_boxOk 2 ⟨647, 655, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_27 :
    ltS1aGap_boxOk 2 ⟨655, 663, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_28 :
    ltS1aGap_boxOk 2 ⟨663, 671, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_29 :
    ltS1aGap_boxOk 2 ⟨671, 679, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_30 :
    ltS1aGap_boxOk 2 ⟨679, 687, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_31 :
    ltS1aGap_boxOk 2 ⟨687, 695, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_32 :
    ltS1aGap_boxOk 2 ⟨695, 703, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_33 :
    ltS1aGap_boxOk 2 ⟨703, 711, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_34 :
    ltS1aGap_boxOk 2 ⟨711, 719, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_35 :
    ltS1aGap_boxOk 2 ⟨719, 727, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_36 :
    ltS1aGap_boxOk 2 ⟨727, 735, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_37 :
    ltS1aGap_boxOk 2 ⟨735, 743, 128, 18, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_38 :
    ltS1aGap_boxOk 2 ⟨743, 747, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_39 :
    ltS1aGap_boxOk 2 ⟨747, 751, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_40 :
    ltS1aGap_boxOk 2 ⟨751, 755, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_41 :
    ltS1aGap_boxOk 2 ⟨755, 759, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_42 :
    ltS1aGap_boxOk 2 ⟨759, 763, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_43 :
    ltS1aGap_boxOk 2 ⟨763, 767, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_44 :
    ltS1aGap_boxOk 2 ⟨767, 771, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_45 :
    ltS1aGap_boxOk 2 ⟨771, 775, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_46 :
    ltS1aGap_boxOk 2 ⟨775, 779, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_47 :
    ltS1aGap_boxOk 2 ⟨779, 783, 128, 17, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_48 :
    ltS1aGap_boxOk 2 ⟨783, 785, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_49 :
    ltS1aGap_boxOk 2 ⟨785, 787, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_50 :
    ltS1aGap_boxOk 2 ⟨787, 789, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_51 :
    ltS1aGap_boxOk 2 ⟨789, 791, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_52 :
    ltS1aGap_boxOk 2 ⟨791, 793, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_53 :
    ltS1aGap_boxOk 2 ⟨793, 795, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_54 :
    ltS1aGap_boxOk 2 ⟨795, 797, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_55 :
    ltS1aGap_boxOk 2 ⟨797, 799, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_56 :
    ltS1aGap_boxOk 2 ⟨799, 801, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_57 :
    ltS1aGap_boxOk 2 ⟨801, 803, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_58 :
    ltS1aGap_boxOk 2 ⟨803, 805, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_59 :
    ltS1aGap_boxOk 2 ⟨805, 807, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_60 :
    ltS1aGap_boxOk 2 ⟨807, 809, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_61 :
    ltS1aGap_boxOk 2 ⟨809, 811, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_62 :
    ltS1aGap_boxOk 2 ⟨811, 813, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_63 :
    ltS1aGap_boxOk 2 ⟨813, 817, 128, 17, 10, 2⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_64 :
    ltS1aGap_boxOk 2 ⟨817, 821, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_65 :
    ltS1aGap_boxOk 2 ⟨821, 825, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_66 :
    ltS1aGap_boxOk 2 ⟨825, 829, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_67 :
    ltS1aGap_boxOk 2 ⟨829, 833, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_68 :
    ltS1aGap_boxOk 2 ⟨833, 837, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_69 :
    ltS1aGap_boxOk 2 ⟨837, 841, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_70 :
    ltS1aGap_boxOk 2 ⟨841, 845, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_71 :
    ltS1aGap_boxOk 2 ⟨845, 849, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_72 :
    ltS1aGap_boxOk 2 ⟨849, 853, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_73 :
    ltS1aGap_boxOk 2 ⟨853, 861, 128, 17, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_74 :
    ltS1aGap_boxOk 2 ⟨861, 869, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_75 :
    ltS1aGap_boxOk 2 ⟨869, 877, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_76 :
    ltS1aGap_boxOk 2 ⟨877, 885, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_77 :
    ltS1aGap_boxOk 2 ⟨885, 893, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_78 :
    ltS1aGap_boxOk 2 ⟨893, 901, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_79 :
    ltS1aGap_boxOk 2 ⟨901, 909, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_80 :
    ltS1aGap_boxOk 2 ⟨909, 917, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_81 :
    ltS1aGap_boxOk 2 ⟨917, 925, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_82 :
    ltS1aGap_boxOk 2 ⟨925, 933, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_83 :
    ltS1aGap_boxOk 2 ⟨933, 941, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_84 :
    ltS1aGap_boxOk 2 ⟨941, 949, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_85 :
    ltS1aGap_boxOk 2 ⟨949, 965, 128, 17, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_86 :
    ltS1aGap_boxOk 2 ⟨965, 981, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_87 :
    ltS1aGap_boxOk 2 ⟨981, 997, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_88 :
    ltS1aGap_boxOk 2 ⟨997, 1013, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_89 :
    ltS1aGap_boxOk 2 ⟨1013, 1029, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_90 :
    ltS1aGap_boxOk 2 ⟨1029, 1045, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_91 :
    ltS1aGap_boxOk 2 ⟨1045, 1061, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_92 :
    ltS1aGap_boxOk 2 ⟨1061, 1077, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_93 :
    ltS1aGap_boxOk 2 ⟨1077, 1093, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_94 :
    ltS1aGap_boxOk 2 ⟨1093, 1109, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_95 :
    ltS1aGap_boxOk 2 ⟨1109, 1125, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_96 :
    ltS1aGap_boxOk 2 ⟨1125, 1141, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_97 :
    ltS1aGap_boxOk 2 ⟨1141, 1157, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_98 :
    ltS1aGap_boxOk 2 ⟨1157, 1173, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_99 :
    ltS1aGap_boxOk 2 ⟨1173, 1189, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_100 :
    ltS1aGap_boxOk 2 ⟨1189, 1205, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_101 :
    ltS1aGap_boxOk 2 ⟨1205, 1237, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_102 :
    ltS1aGap_boxOk 2 ⟨1237, 1269, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_103 :
    ltS1aGap_boxOk 2 ⟨1269, 1301, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_104 :
    ltS1aGap_boxOk 2 ⟨1301, 1333, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_105 :
    ltS1aGap_boxOk 2 ⟨1333, 1365, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_106 :
    ltS1aGap_boxOk 2 ⟨1365, 1397, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_107 :
    ltS1aGap_boxOk 2 ⟨1397, 1429, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_108 :
    ltS1aGap_boxOk 2 ⟨1429, 1461, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_109 :
    ltS1aGap_boxOk 2 ⟨1461, 1493, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_110 :
    ltS1aGap_boxOk 2 ⟨1493, 1525, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_111 :
    ltS1aGap_boxOk 2 ⟨1525, 1557, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_112 :
    ltS1aGap_boxOk 2 ⟨1557, 1589, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_113 :
    ltS1aGap_boxOk 2 ⟨1589, 1621, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_114 :
    ltS1aGap_boxOk 2 ⟨1621, 1653, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_115 :
    ltS1aGap_boxOk 2 ⟨1653, 1685, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_116 :
    ltS1aGap_boxOk 2 ⟨1685, 1717, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_117 :
    ltS1aGap_boxOk 2 ⟨1717, 1749, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_118 :
    ltS1aGap_boxOk 2 ⟨1749, 1813, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_119 :
    ltS1aGap_boxOk 2 ⟨1813, 1877, 128, 13, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_120 :
    ltS1aGap_boxOk 2 ⟨1877, 1941, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_121 :
    ltS1aGap_boxOk 2 ⟨1941, 2005, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_122 :
    ltS1aGap_boxOk 2 ⟨2005, 2069, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_123 :
    ltS1aGap_boxOk 2 ⟨2069, 2133, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_124 :
    ltS1aGap_boxOk 2 ⟨2133, 2197, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_125 :
    ltS1aGap_boxOk 2 ⟨2197, 2261, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_126 :
    ltS1aGap_boxOk 2 ⟨2261, 2325, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_127 :
    ltS1aGap_boxOk 2 ⟨2325, 2389, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_128 :
    ltS1aGap_boxOk 2 ⟨2389, 2453, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_129 :
    ltS1aGap_boxOk 2 ⟨2453, 2517, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_130 :
    ltS1aGap_boxOk 2 ⟨2517, 2645, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_131 :
    ltS1aGap_boxOk 2 ⟨2645, 2773, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_132 :
    ltS1aGap_boxOk 2 ⟨2773, 2901, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_133 :
    ltS1aGap_boxOk 2 ⟨2901, 3029, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_134 :
    ltS1aGap_boxOk 2 ⟨3029, 3157, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_135 :
    ltS1aGap_boxOk 2 ⟨3157, 3285, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_136 :
    ltS1aGap_boxOk 2 ⟨3285, 3413, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_137 :
    ltS1aGap_boxOk 2 ⟨3413, 3541, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_138 :
    ltS1aGap_boxOk 2 ⟨3541, 3669, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_139 :
    ltS1aGap_boxOk 2 ⟨3669, 3797, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_140 :
    ltS1aGap_boxOk 2 ⟨3797, 3925, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_141 :
    ltS1aGap_boxOk 2 ⟨3925, 4181, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_142 :
    ltS1aGap_boxOk 2 ⟨4181, 4437, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_143 :
    ltS1aGap_boxOk 2 ⟨4437, 4693, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_144 :
    ltS1aGap_boxOk 2 ⟨9386, 9813, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_145 :
    ltS1aGap_boxOk 2 ⟨9813, 10240, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS1aGap_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      2 40 1
      807 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      2 40 1
      3 1 (ltS1aGap_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_59 <|
  hr
private theorem ltS1aGap_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      2 40 1
      1877 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      2 40 1
      807 128 (ltS1aGap_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_119 <|
  hr
private theorem ltS1aGap_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      2 40 1
      1877 128 ltS1aGap_sp2_boxes_c2 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS1aGap_sp2_145 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS1aGap_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I ltS1aGap_m11 ltS1aGap_m11Col ltS1aGap_hsI
      2 40 1
      3 1 ltS1aGap_sp2_boxes = true :=
  ltS1aGap_sp2_ok_s0 <|
  ltS1aGap_sp2_ok_s1 <|
  ltS1aGap_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
