/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS53Core

/-!
# Single Spin Chunk 0 for `[0.5135, 0.5140] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS53` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS53_sp2_0 :
    ltS53_boxOk 2 ⟨384, 385, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_1 :
    ltS53_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_2 :
    ltS53_boxOk 2 ⟨387, 391, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_3 :
    ltS53_boxOk 2 ⟨391, 395, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_4 :
    ltS53_boxOk 2 ⟨395, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_5 :
    ltS53_boxOk 2 ⟨399, 403, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_6 :
    ltS53_boxOk 2 ⟨403, 407, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_7 :
    ltS53_boxOk 2 ⟨407, 415, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_8 :
    ltS53_boxOk 2 ⟨415, 423, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_9 :
    ltS53_boxOk 2 ⟨423, 431, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_10 :
    ltS53_boxOk 2 ⟨431, 439, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_11 :
    ltS53_boxOk 2 ⟨439, 447, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_12 :
    ltS53_boxOk 2 ⟨447, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_13 :
    ltS53_boxOk 2 ⟨455, 463, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_14 :
    ltS53_boxOk 2 ⟨463, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_15 :
    ltS53_boxOk 2 ⟨471, 479, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_16 :
    ltS53_boxOk 2 ⟨479, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_17 :
    ltS53_boxOk 2 ⟨487, 495, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_18 :
    ltS53_boxOk 2 ⟨495, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_19 :
    ltS53_boxOk 2 ⟨503, 511, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_20 :
    ltS53_boxOk 2 ⟨511, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_21 :
    ltS53_boxOk 2 ⟨519, 527, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_22 :
    ltS53_boxOk 2 ⟨527, 535, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_23 :
    ltS53_boxOk 2 ⟨535, 543, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_24 :
    ltS53_boxOk 2 ⟨543, 551, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_25 :
    ltS53_boxOk 2 ⟨551, 559, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_26 :
    ltS53_boxOk 2 ⟨559, 567, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_27 :
    ltS53_boxOk 2 ⟨567, 575, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_28 :
    ltS53_boxOk 2 ⟨575, 583, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_29 :
    ltS53_boxOk 2 ⟨583, 591, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_30 :
    ltS53_boxOk 2 ⟨591, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_31 :
    ltS53_boxOk 2 ⟨599, 607, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_32 :
    ltS53_boxOk 2 ⟨607, 615, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_33 :
    ltS53_boxOk 2 ⟨615, 623, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_34 :
    ltS53_boxOk 2 ⟨623, 631, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_35 :
    ltS53_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_36 :
    ltS53_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_37 :
    ltS53_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_38 :
    ltS53_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_39 :
    ltS53_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_40 :
    ltS53_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_41 :
    ltS53_boxOk 2 ⟨655, 659, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_42 :
    ltS53_boxOk 2 ⟨659, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_43 :
    ltS53_boxOk 2 ⟨663, 667, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_44 :
    ltS53_boxOk 2 ⟨667, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_45 :
    ltS53_boxOk 2 ⟨671, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_46 :
    ltS53_boxOk 2 ⟨675, 679, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_47 :
    ltS53_boxOk 2 ⟨679, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_48 :
    ltS53_boxOk 2 ⟨683, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_49 :
    ltS53_boxOk 2 ⟨687, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_50 :
    ltS53_boxOk 2 ⟨691, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_51 :
    ltS53_boxOk 2 ⟨695, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_52 :
    ltS53_boxOk 2 ⟨699, 703, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_53 :
    ltS53_boxOk 2 ⟨703, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_54 :
    ltS53_boxOk 2 ⟨705, 707, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_55 :
    ltS53_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_56 :
    ltS53_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_57 :
    ltS53_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_58 :
    ltS53_boxOk 2 ⟨713, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_59 :
    ltS53_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_60 :
    ltS53_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_61 :
    ltS53_boxOk 2 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_62 :
    ltS53_boxOk 2 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_63 :
    ltS53_boxOk 2 ⟨723, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_64 :
    ltS53_boxOk 2 ⟨725, 727, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_65 :
    ltS53_boxOk 2 ⟨727, 729, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_66 :
    ltS53_boxOk 2 ⟨729, 731, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_67 :
    ltS53_boxOk 2 ⟨731, 732, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_68 :
    ltS53_boxOk 2 ⟨732, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_69 :
    ltS53_boxOk 2 ⟨733, 734, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_70 :
    ltS53_boxOk 2 ⟨734, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_71 :
    ltS53_boxOk 2 ⟨735, 736, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_72 :
    ltS53_boxOk 2 ⟨736, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_73 :
    ltS53_boxOk 2 ⟨737, 738, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_74 :
    ltS53_boxOk 2 ⟨738, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_75 :
    ltS53_boxOk 2 ⟨739, 740, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_76 :
    ltS53_boxOk 2 ⟨740, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_77 :
    ltS53_boxOk 2 ⟨741, 742, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_78 :
    ltS53_boxOk 2 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_79 :
    ltS53_boxOk 2 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_80 :
    ltS53_boxOk 2 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_81 :
    ltS53_boxOk 2 ⟨745, 747, 128, 28, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_82 :
    ltS53_boxOk 2 ⟨747, 749, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_83 :
    ltS53_boxOk 2 ⟨749, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_84 :
    ltS53_boxOk 2 ⟨751, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_85 :
    ltS53_boxOk 2 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_86 :
    ltS53_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_87 :
    ltS53_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_88 :
    ltS53_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_89 :
    ltS53_boxOk 2 ⟨761, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_90 :
    ltS53_boxOk 2 ⟨763, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_91 :
    ltS53_boxOk 2 ⟨765, 767, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_92 :
    ltS53_boxOk 2 ⟨767, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_93 :
    ltS53_boxOk 2 ⟨769, 771, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_94 :
    ltS53_boxOk 2 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_95 :
    ltS53_boxOk 2 ⟨773, 777, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_96 :
    ltS53_boxOk 2 ⟨777, 781, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_97 :
    ltS53_boxOk 2 ⟨781, 785, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_98 :
    ltS53_boxOk 2 ⟨785, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_99 :
    ltS53_boxOk 2 ⟨789, 793, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_100 :
    ltS53_boxOk 2 ⟨793, 797, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_101 :
    ltS53_boxOk 2 ⟨797, 801, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_102 :
    ltS53_boxOk 2 ⟨801, 805, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_103 :
    ltS53_boxOk 2 ⟨805, 809, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_104 :
    ltS53_boxOk 2 ⟨809, 813, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_105 :
    ltS53_boxOk 2 ⟨813, 817, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_106 :
    ltS53_boxOk 2 ⟨817, 821, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_107 :
    ltS53_boxOk 2 ⟨821, 825, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_108 :
    ltS53_boxOk 2 ⟨825, 829, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_109 :
    ltS53_boxOk 2 ⟨829, 833, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_110 :
    ltS53_boxOk 2 ⟨833, 837, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_111 :
    ltS53_boxOk 2 ⟨837, 845, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_112 :
    ltS53_boxOk 2 ⟨845, 853, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_113 :
    ltS53_boxOk 2 ⟨853, 861, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_114 :
    ltS53_boxOk 2 ⟨861, 869, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_115 :
    ltS53_boxOk 2 ⟨869, 877, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_116 :
    ltS53_boxOk 2 ⟨877, 885, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_117 :
    ltS53_boxOk 2 ⟨885, 893, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_118 :
    ltS53_boxOk 2 ⟨893, 901, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_119 :
    ltS53_boxOk 2 ⟨901, 909, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_120 :
    ltS53_boxOk 2 ⟨909, 917, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_121 :
    ltS53_boxOk 2 ⟨917, 925, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_122 :
    ltS53_boxOk 2 ⟨925, 933, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_123 :
    ltS53_boxOk 2 ⟨933, 941, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_124 :
    ltS53_boxOk 2 ⟨941, 949, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_125 :
    ltS53_boxOk 2 ⟨949, 957, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_126 :
    ltS53_boxOk 2 ⟨957, 965, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_127 :
    ltS53_boxOk 2 ⟨965, 973, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_128 :
    ltS53_boxOk 2 ⟨973, 981, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_129 :
    ltS53_boxOk 2 ⟨981, 989, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_130 :
    ltS53_boxOk 2 ⟨989, 997, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_131 :
    ltS53_boxOk 2 ⟨997, 1005, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_132 :
    ltS53_boxOk 2 ⟨1005, 1013, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_133 :
    ltS53_boxOk 2 ⟨1013, 1021, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_134 :
    ltS53_boxOk 2 ⟨1021, 1037, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_135 :
    ltS53_boxOk 2 ⟨1037, 1053, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_136 :
    ltS53_boxOk 2 ⟨1053, 1069, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_137 :
    ltS53_boxOk 2 ⟨1069, 1085, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_138 :
    ltS53_boxOk 2 ⟨1085, 1101, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_139 :
    ltS53_boxOk 2 ⟨1101, 1117, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_140 :
    ltS53_boxOk 2 ⟨1117, 1133, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_141 :
    ltS53_boxOk 2 ⟨1133, 1149, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_142 :
    ltS53_boxOk 2 ⟨1149, 1165, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_143 :
    ltS53_boxOk 2 ⟨1165, 1181, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_144 :
    ltS53_boxOk 2 ⟨1181, 1197, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_145 :
    ltS53_boxOk 2 ⟨1197, 1213, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_146 :
    ltS53_boxOk 2 ⟨1213, 1229, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_147 :
    ltS53_boxOk 2 ⟨1229, 1245, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_148 :
    ltS53_boxOk 2 ⟨1245, 1261, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_149 :
    ltS53_boxOk 2 ⟨1261, 1277, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_150 :
    ltS53_boxOk 2 ⟨1277, 1293, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_151 :
    ltS53_boxOk 2 ⟨1293, 1309, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_152 :
    ltS53_boxOk 2 ⟨1309, 1325, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_153 :
    ltS53_boxOk 2 ⟨1325, 1341, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_154 :
    ltS53_boxOk 2 ⟨1341, 1357, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_155 :
    ltS53_boxOk 2 ⟨1357, 1373, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_156 :
    ltS53_boxOk 2 ⟨1373, 1389, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_157 :
    ltS53_boxOk 2 ⟨1389, 1421, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_158 :
    ltS53_boxOk 2 ⟨1421, 1453, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_159 :
    ltS53_boxOk 2 ⟨1453, 1485, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_160 :
    ltS53_boxOk 2 ⟨1485, 1517, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_161 :
    ltS53_boxOk 2 ⟨1517, 1549, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_162 :
    ltS53_boxOk 2 ⟨1549, 1581, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_163 :
    ltS53_boxOk 2 ⟨1581, 1613, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_164 :
    ltS53_boxOk 2 ⟨1613, 1645, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_165 :
    ltS53_boxOk 2 ⟨1645, 1677, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_166 :
    ltS53_boxOk 2 ⟨1677, 1709, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_167 :
    ltS53_boxOk 2 ⟨1709, 1741, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_168 :
    ltS53_boxOk 2 ⟨1741, 1773, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_169 :
    ltS53_boxOk 2 ⟨1773, 1805, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_170 :
    ltS53_boxOk 2 ⟨1805, 1837, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_171 :
    ltS53_boxOk 2 ⟨1837, 1869, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_172 :
    ltS53_boxOk 2 ⟨1869, 1901, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_173 :
    ltS53_boxOk 2 ⟨1901, 1965, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_174 :
    ltS53_boxOk 2 ⟨1965, 2029, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_175 :
    ltS53_boxOk 2 ⟨2029, 2093, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_176 :
    ltS53_boxOk 2 ⟨2093, 2157, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_177 :
    ltS53_boxOk 2 ⟨2157, 2221, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_178 :
    ltS53_boxOk 2 ⟨2221, 2285, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_179 :
    ltS53_boxOk 2 ⟨2285, 2349, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_180 :
    ltS53_boxOk 2 ⟨2349, 2413, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_181 :
    ltS53_boxOk 2 ⟨2413, 2477, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_182 :
    ltS53_boxOk 2 ⟨2477, 2541, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_183 :
    ltS53_boxOk 2 ⟨2541, 2605, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_184 :
    ltS53_boxOk 2 ⟨2605, 2669, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_185 :
    ltS53_boxOk 2 ⟨2669, 2733, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_186 :
    ltS53_boxOk 2 ⟨2733, 2861, 128, 20, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_187 :
    ltS53_boxOk 2 ⟨2861, 2989, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_188 :
    ltS53_boxOk 2 ⟨2989, 3117, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_189 :
    ltS53_boxOk 2 ⟨3117, 3245, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_190 :
    ltS53_boxOk 2 ⟨3245, 3373, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_191 :
    ltS53_boxOk 2 ⟨3373, 3501, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_192 :
    ltS53_boxOk 2 ⟨3501, 3629, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_193 :
    ltS53_boxOk 2 ⟨3629, 3757, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_194 :
    ltS53_boxOk 2 ⟨3757, 3885, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_195 :
    ltS53_boxOk 2 ⟨3885, 4013, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_196 :
    ltS53_boxOk 2 ⟨4013, 4141, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_197 :
    ltS53_boxOk 2 ⟨4141, 4269, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_198 :
    ltS53_boxOk 2 ⟨4269, 4525, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_199 :
    ltS53_boxOk 2 ⟨4525, 4781, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_200 :
    ltS53_boxOk 2 ⟨4781, 5037, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_201 :
    ltS53_boxOk 2 ⟨5037, 5293, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_202 :
    ltS53_boxOk 2 ⟨5293, 5549, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_203 :
    ltS53_boxOk 2 ⟨5549, 5805, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_204 :
    ltS53_boxOk 2 ⟨5805, 6061, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_205 :
    ltS53_boxOk 2 ⟨6061, 6317, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_206 :
    ltS53_boxOk 2 ⟨6317, 6573, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_207 :
    ltS53_boxOk 2 ⟨6573, 6829, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_208 :
    ltS53_boxOk 2 ⟨6829, 7085, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_209 :
    ltS53_boxOk 2 ⟨7085, 7597, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_210 :
    ltS53_boxOk 2 ⟨7597, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS53_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      717 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      3 1 (ltS53_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_59 <|
  hr
private theorem ltS53_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      909 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      717 128 (ltS53_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_119 <|
  hr
private theorem ltS53_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      2349 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      909 128 (ltS53_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_179 <|
  hr
private theorem ltS53_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      2349 128 ltS53_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS53_sp2_210 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS53_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS53_m11 ltS53_m11Col ltS53_hsI
      2 60 1
      3 1 ltS53_sp2_boxes = true :=
  ltS53_sp2_ok_s0 <|
  ltS53_sp2_ok_s1 <|
  ltS53_sp2_ok_s2 <|
  ltS53_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
