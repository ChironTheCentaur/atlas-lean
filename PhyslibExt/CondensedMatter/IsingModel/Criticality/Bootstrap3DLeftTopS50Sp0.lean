/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS50Core

/-!
# Single Spin Chunk 0 for `[0.5120, 0.5125] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS50` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS50_sp2_0 :
    ltS50_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_1 :
    ltS50_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_2 :
    ltS50_boxOk 2 ⟨387, 391, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_3 :
    ltS50_boxOk 2 ⟨391, 395, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_4 :
    ltS50_boxOk 2 ⟨395, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_5 :
    ltS50_boxOk 2 ⟨399, 403, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_6 :
    ltS50_boxOk 2 ⟨403, 407, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_7 :
    ltS50_boxOk 2 ⟨407, 415, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_8 :
    ltS50_boxOk 2 ⟨415, 423, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_9 :
    ltS50_boxOk 2 ⟨423, 431, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_10 :
    ltS50_boxOk 2 ⟨431, 439, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_11 :
    ltS50_boxOk 2 ⟨439, 447, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_12 :
    ltS50_boxOk 2 ⟨447, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_13 :
    ltS50_boxOk 2 ⟨455, 463, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_14 :
    ltS50_boxOk 2 ⟨463, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_15 :
    ltS50_boxOk 2 ⟨471, 479, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_16 :
    ltS50_boxOk 2 ⟨479, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_17 :
    ltS50_boxOk 2 ⟨487, 495, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_18 :
    ltS50_boxOk 2 ⟨495, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_19 :
    ltS50_boxOk 2 ⟨503, 511, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_20 :
    ltS50_boxOk 2 ⟨511, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_21 :
    ltS50_boxOk 2 ⟨519, 527, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_22 :
    ltS50_boxOk 2 ⟨527, 535, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_23 :
    ltS50_boxOk 2 ⟨535, 543, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_24 :
    ltS50_boxOk 2 ⟨543, 551, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_25 :
    ltS50_boxOk 2 ⟨551, 559, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_26 :
    ltS50_boxOk 2 ⟨559, 567, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_27 :
    ltS50_boxOk 2 ⟨567, 575, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_28 :
    ltS50_boxOk 2 ⟨575, 583, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_29 :
    ltS50_boxOk 2 ⟨583, 591, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_30 :
    ltS50_boxOk 2 ⟨591, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_31 :
    ltS50_boxOk 2 ⟨599, 607, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_32 :
    ltS50_boxOk 2 ⟨607, 615, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_33 :
    ltS50_boxOk 2 ⟨615, 623, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_34 :
    ltS50_boxOk 2 ⟨623, 631, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_35 :
    ltS50_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_36 :
    ltS50_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_37 :
    ltS50_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_38 :
    ltS50_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_39 :
    ltS50_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_40 :
    ltS50_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_41 :
    ltS50_boxOk 2 ⟨655, 659, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_42 :
    ltS50_boxOk 2 ⟨659, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_43 :
    ltS50_boxOk 2 ⟨663, 667, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_44 :
    ltS50_boxOk 2 ⟨667, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_45 :
    ltS50_boxOk 2 ⟨671, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_46 :
    ltS50_boxOk 2 ⟨675, 679, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_47 :
    ltS50_boxOk 2 ⟨679, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_48 :
    ltS50_boxOk 2 ⟨683, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_49 :
    ltS50_boxOk 2 ⟨687, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_50 :
    ltS50_boxOk 2 ⟨691, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_51 :
    ltS50_boxOk 2 ⟨695, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_52 :
    ltS50_boxOk 2 ⟨699, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_53 :
    ltS50_boxOk 2 ⟨703, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_54 :
    ltS50_boxOk 2 ⟨705, 707, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_55 :
    ltS50_boxOk 2 ⟨707, 709, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_56 :
    ltS50_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_57 :
    ltS50_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_58 :
    ltS50_boxOk 2 ⟨713, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_59 :
    ltS50_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_60 :
    ltS50_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_61 :
    ltS50_boxOk 2 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_62 :
    ltS50_boxOk 2 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_63 :
    ltS50_boxOk 2 ⟨723, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_64 :
    ltS50_boxOk 2 ⟨725, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_65 :
    ltS50_boxOk 2 ⟨727, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_66 :
    ltS50_boxOk 2 ⟨729, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_67 :
    ltS50_boxOk 2 ⟨731, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_68 :
    ltS50_boxOk 2 ⟨733, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_69 :
    ltS50_boxOk 2 ⟨735, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_70 :
    ltS50_boxOk 2 ⟨737, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_71 :
    ltS50_boxOk 2 ⟨739, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_72 :
    ltS50_boxOk 2 ⟨741, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_73 :
    ltS50_boxOk 2 ⟨743, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_74 :
    ltS50_boxOk 2 ⟨745, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_75 :
    ltS50_boxOk 2 ⟨747, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_76 :
    ltS50_boxOk 2 ⟨749, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_77 :
    ltS50_boxOk 2 ⟨751, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_78 :
    ltS50_boxOk 2 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_79 :
    ltS50_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_80 :
    ltS50_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_81 :
    ltS50_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_82 :
    ltS50_boxOk 2 ⟨761, 763, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_83 :
    ltS50_boxOk 2 ⟨763, 765, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_84 :
    ltS50_boxOk 2 ⟨765, 767, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_85 :
    ltS50_boxOk 2 ⟨767, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_86 :
    ltS50_boxOk 2 ⟨769, 773, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_87 :
    ltS50_boxOk 2 ⟨773, 777, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_88 :
    ltS50_boxOk 2 ⟨777, 781, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_89 :
    ltS50_boxOk 2 ⟨781, 785, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_90 :
    ltS50_boxOk 2 ⟨785, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_91 :
    ltS50_boxOk 2 ⟨789, 793, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_92 :
    ltS50_boxOk 2 ⟨793, 797, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_93 :
    ltS50_boxOk 2 ⟨797, 801, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_94 :
    ltS50_boxOk 2 ⟨801, 805, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_95 :
    ltS50_boxOk 2 ⟨805, 809, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_96 :
    ltS50_boxOk 2 ⟨809, 813, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_97 :
    ltS50_boxOk 2 ⟨813, 817, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_98 :
    ltS50_boxOk 2 ⟨817, 821, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_99 :
    ltS50_boxOk 2 ⟨821, 825, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_100 :
    ltS50_boxOk 2 ⟨825, 829, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_101 :
    ltS50_boxOk 2 ⟨829, 833, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_102 :
    ltS50_boxOk 2 ⟨833, 837, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_103 :
    ltS50_boxOk 2 ⟨837, 845, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_104 :
    ltS50_boxOk 2 ⟨845, 853, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_105 :
    ltS50_boxOk 2 ⟨853, 861, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_106 :
    ltS50_boxOk 2 ⟨861, 869, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_107 :
    ltS50_boxOk 2 ⟨869, 877, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_108 :
    ltS50_boxOk 2 ⟨877, 885, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_109 :
    ltS50_boxOk 2 ⟨885, 893, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_110 :
    ltS50_boxOk 2 ⟨893, 901, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_111 :
    ltS50_boxOk 2 ⟨901, 909, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_112 :
    ltS50_boxOk 2 ⟨909, 917, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_113 :
    ltS50_boxOk 2 ⟨917, 925, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_114 :
    ltS50_boxOk 2 ⟨925, 933, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_115 :
    ltS50_boxOk 2 ⟨933, 941, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_116 :
    ltS50_boxOk 2 ⟨941, 949, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_117 :
    ltS50_boxOk 2 ⟨949, 957, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_118 :
    ltS50_boxOk 2 ⟨957, 965, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_119 :
    ltS50_boxOk 2 ⟨965, 973, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_120 :
    ltS50_boxOk 2 ⟨973, 981, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_121 :
    ltS50_boxOk 2 ⟨981, 989, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_122 :
    ltS50_boxOk 2 ⟨989, 997, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_123 :
    ltS50_boxOk 2 ⟨997, 1005, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_124 :
    ltS50_boxOk 2 ⟨1005, 1013, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_125 :
    ltS50_boxOk 2 ⟨1013, 1021, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_126 :
    ltS50_boxOk 2 ⟨1021, 1037, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_127 :
    ltS50_boxOk 2 ⟨1037, 1053, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_128 :
    ltS50_boxOk 2 ⟨1053, 1069, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_129 :
    ltS50_boxOk 2 ⟨1069, 1085, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_130 :
    ltS50_boxOk 2 ⟨1085, 1101, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_131 :
    ltS50_boxOk 2 ⟨1101, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_132 :
    ltS50_boxOk 2 ⟨1117, 1133, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_133 :
    ltS50_boxOk 2 ⟨1133, 1149, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_134 :
    ltS50_boxOk 2 ⟨1149, 1165, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_135 :
    ltS50_boxOk 2 ⟨1165, 1181, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_136 :
    ltS50_boxOk 2 ⟨1181, 1197, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_137 :
    ltS50_boxOk 2 ⟨1197, 1213, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_138 :
    ltS50_boxOk 2 ⟨1213, 1229, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_139 :
    ltS50_boxOk 2 ⟨1229, 1245, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_140 :
    ltS50_boxOk 2 ⟨1245, 1261, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_141 :
    ltS50_boxOk 2 ⟨1261, 1277, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_142 :
    ltS50_boxOk 2 ⟨1277, 1293, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_143 :
    ltS50_boxOk 2 ⟨1293, 1309, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_144 :
    ltS50_boxOk 2 ⟨1309, 1325, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_145 :
    ltS50_boxOk 2 ⟨1325, 1341, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_146 :
    ltS50_boxOk 2 ⟨1341, 1357, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_147 :
    ltS50_boxOk 2 ⟨1357, 1373, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_148 :
    ltS50_boxOk 2 ⟨1373, 1405, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_149 :
    ltS50_boxOk 2 ⟨1405, 1437, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_150 :
    ltS50_boxOk 2 ⟨1437, 1469, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_151 :
    ltS50_boxOk 2 ⟨1469, 1501, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_152 :
    ltS50_boxOk 2 ⟨1501, 1533, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_153 :
    ltS50_boxOk 2 ⟨1533, 1565, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_154 :
    ltS50_boxOk 2 ⟨1565, 1597, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_155 :
    ltS50_boxOk 2 ⟨1597, 1629, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_156 :
    ltS50_boxOk 2 ⟨1629, 1661, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_157 :
    ltS50_boxOk 2 ⟨1661, 1693, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_158 :
    ltS50_boxOk 2 ⟨1693, 1725, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_159 :
    ltS50_boxOk 2 ⟨1725, 1757, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_160 :
    ltS50_boxOk 2 ⟨1757, 1789, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_161 :
    ltS50_boxOk 2 ⟨1789, 1821, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_162 :
    ltS50_boxOk 2 ⟨1821, 1853, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_163 :
    ltS50_boxOk 2 ⟨1853, 1885, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_164 :
    ltS50_boxOk 2 ⟨1885, 1949, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_165 :
    ltS50_boxOk 2 ⟨1949, 2013, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_166 :
    ltS50_boxOk 2 ⟨2013, 2077, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_167 :
    ltS50_boxOk 2 ⟨2077, 2141, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_168 :
    ltS50_boxOk 2 ⟨2141, 2205, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_169 :
    ltS50_boxOk 2 ⟨2205, 2269, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_170 :
    ltS50_boxOk 2 ⟨2269, 2333, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_171 :
    ltS50_boxOk 2 ⟨2333, 2397, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_172 :
    ltS50_boxOk 2 ⟨2397, 2461, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_173 :
    ltS50_boxOk 2 ⟨2461, 2525, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_174 :
    ltS50_boxOk 2 ⟨2525, 2589, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_175 :
    ltS50_boxOk 2 ⟨2589, 2653, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_176 :
    ltS50_boxOk 2 ⟨2653, 2717, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_177 :
    ltS50_boxOk 2 ⟨2717, 2845, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_178 :
    ltS50_boxOk 2 ⟨2845, 2973, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_179 :
    ltS50_boxOk 2 ⟨2973, 3101, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_180 :
    ltS50_boxOk 2 ⟨3101, 3229, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_181 :
    ltS50_boxOk 2 ⟨3229, 3357, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_182 :
    ltS50_boxOk 2 ⟨3357, 3485, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_183 :
    ltS50_boxOk 2 ⟨3485, 3613, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_184 :
    ltS50_boxOk 2 ⟨3613, 3741, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_185 :
    ltS50_boxOk 2 ⟨3741, 3869, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_186 :
    ltS50_boxOk 2 ⟨3869, 3997, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_187 :
    ltS50_boxOk 2 ⟨3997, 4125, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_188 :
    ltS50_boxOk 2 ⟨4125, 4253, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_189 :
    ltS50_boxOk 2 ⟨4253, 4509, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_190 :
    ltS50_boxOk 2 ⟨4509, 4765, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_191 :
    ltS50_boxOk 2 ⟨4765, 5021, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_192 :
    ltS50_boxOk 2 ⟨5021, 5277, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_193 :
    ltS50_boxOk 2 ⟨5277, 5533, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_194 :
    ltS50_boxOk 2 ⟨5533, 5789, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_195 :
    ltS50_boxOk 2 ⟨5789, 6045, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_196 :
    ltS50_boxOk 2 ⟨6045, 6301, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_197 :
    ltS50_boxOk 2 ⟨6301, 6557, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_198 :
    ltS50_boxOk 2 ⟨6557, 6813, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_199 :
    ltS50_boxOk 2 ⟨6813, 7069, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_200 :
    ltS50_boxOk 2 ⟨7069, 7581, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_201 :
    ltS50_boxOk 2 ⟨7581, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS50_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      717 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      3 1 (ltS50_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_59 <|
  hr
private theorem ltS50_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      973 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      717 128 (ltS50_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_119 <|
  hr
private theorem ltS50_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      3101 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      973 128 (ltS50_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_179 <|
  hr
private theorem ltS50_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      3101 128 ltS50_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS50_sp2_201 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS50_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS50_m11 ltS50_m11Col ltS50_hsI
      2 60 1
      3 1 ltS50_sp2_boxes = true :=
  ltS50_sp2_ok_s0 <|
  ltS50_sp2_ok_s1 <|
  ltS50_sp2_ok_s2 <|
  ltS50_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
