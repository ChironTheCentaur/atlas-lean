/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS51Core

/-!
# Single Spin Chunk 0 for `[0.5125, 0.5130] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS51` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS51_sp2_0 :
    ltS51_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_1 :
    ltS51_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_2 :
    ltS51_boxOk 2 ⟨387, 391, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_3 :
    ltS51_boxOk 2 ⟨391, 395, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_4 :
    ltS51_boxOk 2 ⟨395, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_5 :
    ltS51_boxOk 2 ⟨399, 403, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_6 :
    ltS51_boxOk 2 ⟨403, 407, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_7 :
    ltS51_boxOk 2 ⟨407, 415, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_8 :
    ltS51_boxOk 2 ⟨415, 423, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_9 :
    ltS51_boxOk 2 ⟨423, 431, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_10 :
    ltS51_boxOk 2 ⟨431, 439, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_11 :
    ltS51_boxOk 2 ⟨439, 447, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_12 :
    ltS51_boxOk 2 ⟨447, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_13 :
    ltS51_boxOk 2 ⟨455, 463, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_14 :
    ltS51_boxOk 2 ⟨463, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_15 :
    ltS51_boxOk 2 ⟨471, 479, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_16 :
    ltS51_boxOk 2 ⟨479, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_17 :
    ltS51_boxOk 2 ⟨487, 495, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_18 :
    ltS51_boxOk 2 ⟨495, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_19 :
    ltS51_boxOk 2 ⟨503, 511, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_20 :
    ltS51_boxOk 2 ⟨511, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_21 :
    ltS51_boxOk 2 ⟨519, 527, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_22 :
    ltS51_boxOk 2 ⟨527, 535, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_23 :
    ltS51_boxOk 2 ⟨535, 543, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_24 :
    ltS51_boxOk 2 ⟨543, 551, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_25 :
    ltS51_boxOk 2 ⟨551, 559, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_26 :
    ltS51_boxOk 2 ⟨559, 567, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_27 :
    ltS51_boxOk 2 ⟨567, 575, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_28 :
    ltS51_boxOk 2 ⟨575, 583, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_29 :
    ltS51_boxOk 2 ⟨583, 591, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_30 :
    ltS51_boxOk 2 ⟨591, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_31 :
    ltS51_boxOk 2 ⟨599, 607, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_32 :
    ltS51_boxOk 2 ⟨607, 615, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_33 :
    ltS51_boxOk 2 ⟨615, 623, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_34 :
    ltS51_boxOk 2 ⟨623, 631, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_35 :
    ltS51_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_36 :
    ltS51_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_37 :
    ltS51_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_38 :
    ltS51_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_39 :
    ltS51_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_40 :
    ltS51_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_41 :
    ltS51_boxOk 2 ⟨655, 659, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_42 :
    ltS51_boxOk 2 ⟨659, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_43 :
    ltS51_boxOk 2 ⟨663, 667, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_44 :
    ltS51_boxOk 2 ⟨667, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_45 :
    ltS51_boxOk 2 ⟨671, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_46 :
    ltS51_boxOk 2 ⟨675, 679, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_47 :
    ltS51_boxOk 2 ⟨679, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_48 :
    ltS51_boxOk 2 ⟨683, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_49 :
    ltS51_boxOk 2 ⟨687, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_50 :
    ltS51_boxOk 2 ⟨691, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_51 :
    ltS51_boxOk 2 ⟨695, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_52 :
    ltS51_boxOk 2 ⟨699, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_53 :
    ltS51_boxOk 2 ⟨703, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_54 :
    ltS51_boxOk 2 ⟨705, 707, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_55 :
    ltS51_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_56 :
    ltS51_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_57 :
    ltS51_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_58 :
    ltS51_boxOk 2 ⟨713, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_59 :
    ltS51_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_60 :
    ltS51_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_61 :
    ltS51_boxOk 2 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_62 :
    ltS51_boxOk 2 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_63 :
    ltS51_boxOk 2 ⟨723, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_64 :
    ltS51_boxOk 2 ⟨725, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_65 :
    ltS51_boxOk 2 ⟨727, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_66 :
    ltS51_boxOk 2 ⟨729, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_67 :
    ltS51_boxOk 2 ⟨731, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_68 :
    ltS51_boxOk 2 ⟨733, 735, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_69 :
    ltS51_boxOk 2 ⟨735, 737, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_70 :
    ltS51_boxOk 2 ⟨737, 739, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_71 :
    ltS51_boxOk 2 ⟨739, 741, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_72 :
    ltS51_boxOk 2 ⟨741, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_73 :
    ltS51_boxOk 2 ⟨743, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_74 :
    ltS51_boxOk 2 ⟨745, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_75 :
    ltS51_boxOk 2 ⟨747, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_76 :
    ltS51_boxOk 2 ⟨749, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_77 :
    ltS51_boxOk 2 ⟨751, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_78 :
    ltS51_boxOk 2 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_79 :
    ltS51_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_80 :
    ltS51_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_81 :
    ltS51_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_82 :
    ltS51_boxOk 2 ⟨761, 763, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_83 :
    ltS51_boxOk 2 ⟨763, 765, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_84 :
    ltS51_boxOk 2 ⟨765, 767, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_85 :
    ltS51_boxOk 2 ⟨767, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_86 :
    ltS51_boxOk 2 ⟨769, 771, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_87 :
    ltS51_boxOk 2 ⟨771, 775, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_88 :
    ltS51_boxOk 2 ⟨775, 779, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_89 :
    ltS51_boxOk 2 ⟨779, 783, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_90 :
    ltS51_boxOk 2 ⟨783, 787, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_91 :
    ltS51_boxOk 2 ⟨787, 791, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_92 :
    ltS51_boxOk 2 ⟨791, 795, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_93 :
    ltS51_boxOk 2 ⟨795, 799, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_94 :
    ltS51_boxOk 2 ⟨799, 803, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_95 :
    ltS51_boxOk 2 ⟨803, 807, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_96 :
    ltS51_boxOk 2 ⟨807, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_97 :
    ltS51_boxOk 2 ⟨811, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_98 :
    ltS51_boxOk 2 ⟨815, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_99 :
    ltS51_boxOk 2 ⟨819, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_100 :
    ltS51_boxOk 2 ⟨823, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_101 :
    ltS51_boxOk 2 ⟨827, 831, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_102 :
    ltS51_boxOk 2 ⟨831, 835, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_103 :
    ltS51_boxOk 2 ⟨835, 839, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_104 :
    ltS51_boxOk 2 ⟨839, 847, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_105 :
    ltS51_boxOk 2 ⟨847, 855, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_106 :
    ltS51_boxOk 2 ⟨855, 863, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_107 :
    ltS51_boxOk 2 ⟨863, 871, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_108 :
    ltS51_boxOk 2 ⟨871, 879, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_109 :
    ltS51_boxOk 2 ⟨879, 887, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_110 :
    ltS51_boxOk 2 ⟨887, 895, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_111 :
    ltS51_boxOk 2 ⟨895, 903, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_112 :
    ltS51_boxOk 2 ⟨903, 911, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_113 :
    ltS51_boxOk 2 ⟨911, 919, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_114 :
    ltS51_boxOk 2 ⟨919, 927, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_115 :
    ltS51_boxOk 2 ⟨927, 935, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_116 :
    ltS51_boxOk 2 ⟨935, 943, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_117 :
    ltS51_boxOk 2 ⟨943, 951, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_118 :
    ltS51_boxOk 2 ⟨951, 959, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_119 :
    ltS51_boxOk 2 ⟨959, 967, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_120 :
    ltS51_boxOk 2 ⟨967, 975, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_121 :
    ltS51_boxOk 2 ⟨975, 983, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_122 :
    ltS51_boxOk 2 ⟨983, 991, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_123 :
    ltS51_boxOk 2 ⟨991, 999, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_124 :
    ltS51_boxOk 2 ⟨999, 1007, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_125 :
    ltS51_boxOk 2 ⟨1007, 1015, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_126 :
    ltS51_boxOk 2 ⟨1015, 1023, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_127 :
    ltS51_boxOk 2 ⟨1023, 1039, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_128 :
    ltS51_boxOk 2 ⟨1039, 1055, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_129 :
    ltS51_boxOk 2 ⟨1055, 1071, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_130 :
    ltS51_boxOk 2 ⟨1071, 1087, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_131 :
    ltS51_boxOk 2 ⟨1087, 1103, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_132 :
    ltS51_boxOk 2 ⟨1103, 1119, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_133 :
    ltS51_boxOk 2 ⟨1119, 1135, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_134 :
    ltS51_boxOk 2 ⟨1135, 1151, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_135 :
    ltS51_boxOk 2 ⟨1151, 1167, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_136 :
    ltS51_boxOk 2 ⟨1167, 1183, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_137 :
    ltS51_boxOk 2 ⟨1183, 1199, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_138 :
    ltS51_boxOk 2 ⟨1199, 1215, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_139 :
    ltS51_boxOk 2 ⟨1215, 1231, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_140 :
    ltS51_boxOk 2 ⟨1231, 1247, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_141 :
    ltS51_boxOk 2 ⟨1247, 1263, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_142 :
    ltS51_boxOk 2 ⟨1263, 1279, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_143 :
    ltS51_boxOk 2 ⟨1279, 1295, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_144 :
    ltS51_boxOk 2 ⟨1295, 1311, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_145 :
    ltS51_boxOk 2 ⟨1311, 1327, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_146 :
    ltS51_boxOk 2 ⟨1327, 1343, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_147 :
    ltS51_boxOk 2 ⟨1343, 1359, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_148 :
    ltS51_boxOk 2 ⟨1359, 1375, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_149 :
    ltS51_boxOk 2 ⟨1375, 1407, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_150 :
    ltS51_boxOk 2 ⟨1407, 1439, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_151 :
    ltS51_boxOk 2 ⟨1439, 1471, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_152 :
    ltS51_boxOk 2 ⟨1471, 1503, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_153 :
    ltS51_boxOk 2 ⟨1503, 1535, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_154 :
    ltS51_boxOk 2 ⟨1535, 1567, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_155 :
    ltS51_boxOk 2 ⟨1567, 1599, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_156 :
    ltS51_boxOk 2 ⟨1599, 1631, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_157 :
    ltS51_boxOk 2 ⟨1631, 1663, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_158 :
    ltS51_boxOk 2 ⟨1663, 1695, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_159 :
    ltS51_boxOk 2 ⟨1695, 1727, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_160 :
    ltS51_boxOk 2 ⟨1727, 1759, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_161 :
    ltS51_boxOk 2 ⟨1759, 1791, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_162 :
    ltS51_boxOk 2 ⟨1791, 1823, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_163 :
    ltS51_boxOk 2 ⟨1823, 1855, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_164 :
    ltS51_boxOk 2 ⟨1855, 1887, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_165 :
    ltS51_boxOk 2 ⟨1887, 1951, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_166 :
    ltS51_boxOk 2 ⟨1951, 2015, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_167 :
    ltS51_boxOk 2 ⟨2015, 2079, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_168 :
    ltS51_boxOk 2 ⟨2079, 2143, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_169 :
    ltS51_boxOk 2 ⟨2143, 2207, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_170 :
    ltS51_boxOk 2 ⟨2207, 2271, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_171 :
    ltS51_boxOk 2 ⟨2271, 2335, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_172 :
    ltS51_boxOk 2 ⟨2335, 2399, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_173 :
    ltS51_boxOk 2 ⟨2399, 2463, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_174 :
    ltS51_boxOk 2 ⟨2463, 2527, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_175 :
    ltS51_boxOk 2 ⟨2527, 2591, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_176 :
    ltS51_boxOk 2 ⟨2591, 2655, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_177 :
    ltS51_boxOk 2 ⟨2655, 2719, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_178 :
    ltS51_boxOk 2 ⟨2719, 2847, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_179 :
    ltS51_boxOk 2 ⟨2847, 2975, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_180 :
    ltS51_boxOk 2 ⟨2975, 3103, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_181 :
    ltS51_boxOk 2 ⟨3103, 3231, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_182 :
    ltS51_boxOk 2 ⟨3231, 3359, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_183 :
    ltS51_boxOk 2 ⟨3359, 3487, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_184 :
    ltS51_boxOk 2 ⟨3487, 3615, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_185 :
    ltS51_boxOk 2 ⟨3615, 3743, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_186 :
    ltS51_boxOk 2 ⟨3743, 3871, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_187 :
    ltS51_boxOk 2 ⟨3871, 3999, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_188 :
    ltS51_boxOk 2 ⟨3999, 4127, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_189 :
    ltS51_boxOk 2 ⟨4127, 4255, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_190 :
    ltS51_boxOk 2 ⟨4255, 4511, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_191 :
    ltS51_boxOk 2 ⟨4511, 4767, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_192 :
    ltS51_boxOk 2 ⟨4767, 5023, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_193 :
    ltS51_boxOk 2 ⟨5023, 5279, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_194 :
    ltS51_boxOk 2 ⟨5279, 5535, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_195 :
    ltS51_boxOk 2 ⟨5535, 5791, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_196 :
    ltS51_boxOk 2 ⟨5791, 6047, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_197 :
    ltS51_boxOk 2 ⟨6047, 6303, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_198 :
    ltS51_boxOk 2 ⟨6303, 6559, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_199 :
    ltS51_boxOk 2 ⟨6559, 6815, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_200 :
    ltS51_boxOk 2 ⟨6815, 7071, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_201 :
    ltS51_boxOk 2 ⟨7071, 7583, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_202 :
    ltS51_boxOk 2 ⟨7583, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS51_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      717 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      3 1 (ltS51_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_59 <|
  hr
private theorem ltS51_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      967 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      717 128 (ltS51_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_119 <|
  hr
private theorem ltS51_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      2975 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      967 128 (ltS51_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_179 <|
  hr
private theorem ltS51_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      2975 128 ltS51_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS51_sp2_202 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS51_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS51_m11 ltS51_m11Col ltS51_hsI
      2 60 1
      3 1 ltS51_sp2_boxes = true :=
  ltS51_sp2_ok_s0 <|
  ltS51_sp2_ok_s1 <|
  ltS51_sp2_ok_s2 <|
  ltS51_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
