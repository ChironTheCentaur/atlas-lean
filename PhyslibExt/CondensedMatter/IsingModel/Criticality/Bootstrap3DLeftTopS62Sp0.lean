/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS62Core

/-!
# Single Spin Chunk 0 for `[0.51560, 0.51590] x [1.41, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS62` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS62_sp2_0 :
    ltS62_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_1 :
    ltS62_boxOk 2 ⟨385, 387, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_2 :
    ltS62_boxOk 2 ⟨387, 391, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_3 :
    ltS62_boxOk 2 ⟨391, 399, 128, 29, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_4 :
    ltS62_boxOk 2 ⟨399, 407, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_5 :
    ltS62_boxOk 2 ⟨407, 415, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_6 :
    ltS62_boxOk 2 ⟨415, 423, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_7 :
    ltS62_boxOk 2 ⟨423, 431, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_8 :
    ltS62_boxOk 2 ⟨431, 439, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_9 :
    ltS62_boxOk 2 ⟨439, 447, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_10 :
    ltS62_boxOk 2 ⟨447, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_11 :
    ltS62_boxOk 2 ⟨455, 463, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_12 :
    ltS62_boxOk 2 ⟨463, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_13 :
    ltS62_boxOk 2 ⟨471, 479, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_14 :
    ltS62_boxOk 2 ⟨479, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_15 :
    ltS62_boxOk 2 ⟨487, 495, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_16 :
    ltS62_boxOk 2 ⟨495, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_17 :
    ltS62_boxOk 2 ⟨503, 511, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_18 :
    ltS62_boxOk 2 ⟨511, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_19 :
    ltS62_boxOk 2 ⟨519, 527, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_20 :
    ltS62_boxOk 2 ⟨527, 535, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_21 :
    ltS62_boxOk 2 ⟨535, 543, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_22 :
    ltS62_boxOk 2 ⟨543, 551, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_23 :
    ltS62_boxOk 2 ⟨551, 559, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_24 :
    ltS62_boxOk 2 ⟨559, 567, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_25 :
    ltS62_boxOk 2 ⟨567, 575, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_26 :
    ltS62_boxOk 2 ⟨575, 583, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_27 :
    ltS62_boxOk 2 ⟨583, 591, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_28 :
    ltS62_boxOk 2 ⟨591, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_29 :
    ltS62_boxOk 2 ⟨599, 607, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_30 :
    ltS62_boxOk 2 ⟨607, 611, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_31 :
    ltS62_boxOk 2 ⟨611, 615, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_32 :
    ltS62_boxOk 2 ⟨615, 619, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_33 :
    ltS62_boxOk 2 ⟨619, 623, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_34 :
    ltS62_boxOk 2 ⟨623, 627, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_35 :
    ltS62_boxOk 2 ⟨627, 631, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_36 :
    ltS62_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_37 :
    ltS62_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_38 :
    ltS62_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_39 :
    ltS62_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_40 :
    ltS62_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_41 :
    ltS62_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_42 :
    ltS62_boxOk 2 ⟨655, 659, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_43 :
    ltS62_boxOk 2 ⟨659, 663, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_44 :
    ltS62_boxOk 2 ⟨663, 667, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_45 :
    ltS62_boxOk 2 ⟨667, 669, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_46 :
    ltS62_boxOk 2 ⟨669, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_47 :
    ltS62_boxOk 2 ⟨671, 673, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_48 :
    ltS62_boxOk 2 ⟨673, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_49 :
    ltS62_boxOk 2 ⟨675, 677, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_50 :
    ltS62_boxOk 2 ⟨677, 679, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_51 :
    ltS62_boxOk 2 ⟨679, 681, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_52 :
    ltS62_boxOk 2 ⟨681, 683, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_53 :
    ltS62_boxOk 2 ⟨683, 685, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_54 :
    ltS62_boxOk 2 ⟨685, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_55 :
    ltS62_boxOk 2 ⟨687, 689, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_56 :
    ltS62_boxOk 2 ⟨689, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_57 :
    ltS62_boxOk 2 ⟨691, 693, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_58 :
    ltS62_boxOk 2 ⟨693, 695, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_59 :
    ltS62_boxOk 2 ⟨695, 697, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_60 :
    ltS62_boxOk 2 ⟨697, 699, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_61 :
    ltS62_boxOk 2 ⟨699, 701, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_62 :
    ltS62_boxOk 2 ⟨701, 703, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_63 :
    ltS62_boxOk 2 ⟨703, 705, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_64 :
    ltS62_boxOk 2 ⟨705, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_65 :
    ltS62_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_66 :
    ltS62_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_67 :
    ltS62_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_68 :
    ltS62_boxOk 2 ⟨713, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_69 :
    ltS62_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_70 :
    ltS62_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_71 :
    ltS62_boxOk 2 ⟨719, 721, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_72 :
    ltS62_boxOk 2 ⟨721, 723, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_73 :
    ltS62_boxOk 2 ⟨723, 725, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_74 :
    ltS62_boxOk 2 ⟨725, 727, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_75 :
    ltS62_boxOk 2 ⟨727, 729, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_76 :
    ltS62_boxOk 2 ⟨729, 731, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_77 :
    ltS62_boxOk 2 ⟨731, 735, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_78 :
    ltS62_boxOk 2 ⟨735, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_79 :
    ltS62_boxOk 2 ⟨739, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_80 :
    ltS62_boxOk 2 ⟨743, 747, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_81 :
    ltS62_boxOk 2 ⟨747, 751, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_82 :
    ltS62_boxOk 2 ⟨751, 755, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_83 :
    ltS62_boxOk 2 ⟨755, 759, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_84 :
    ltS62_boxOk 2 ⟨759, 763, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_85 :
    ltS62_boxOk 2 ⟨763, 767, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_86 :
    ltS62_boxOk 2 ⟨767, 771, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_87 :
    ltS62_boxOk 2 ⟨771, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_88 :
    ltS62_boxOk 2 ⟨775, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_89 :
    ltS62_boxOk 2 ⟨779, 783, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_90 :
    ltS62_boxOk 2 ⟨783, 787, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_91 :
    ltS62_boxOk 2 ⟨787, 791, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_92 :
    ltS62_boxOk 2 ⟨791, 795, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_93 :
    ltS62_boxOk 2 ⟨795, 799, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_94 :
    ltS62_boxOk 2 ⟨799, 803, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_95 :
    ltS62_boxOk 2 ⟨803, 807, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_96 :
    ltS62_boxOk 2 ⟨807, 815, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_97 :
    ltS62_boxOk 2 ⟨815, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_98 :
    ltS62_boxOk 2 ⟨823, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_99 :
    ltS62_boxOk 2 ⟨831, 839, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_100 :
    ltS62_boxOk 2 ⟨839, 847, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_101 :
    ltS62_boxOk 2 ⟨847, 855, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_102 :
    ltS62_boxOk 2 ⟨855, 863, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_103 :
    ltS62_boxOk 2 ⟨863, 871, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_104 :
    ltS62_boxOk 2 ⟨871, 879, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_105 :
    ltS62_boxOk 2 ⟨879, 887, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_106 :
    ltS62_boxOk 2 ⟨887, 895, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_107 :
    ltS62_boxOk 2 ⟨895, 903, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_108 :
    ltS62_boxOk 2 ⟨903, 911, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_109 :
    ltS62_boxOk 2 ⟨911, 919, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_110 :
    ltS62_boxOk 2 ⟨919, 927, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_111 :
    ltS62_boxOk 2 ⟨927, 935, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_112 :
    ltS62_boxOk 2 ⟨935, 943, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_113 :
    ltS62_boxOk 2 ⟨943, 951, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_114 :
    ltS62_boxOk 2 ⟨951, 959, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_115 :
    ltS62_boxOk 2 ⟨959, 967, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_116 :
    ltS62_boxOk 2 ⟨967, 975, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_117 :
    ltS62_boxOk 2 ⟨975, 983, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_118 :
    ltS62_boxOk 2 ⟨983, 991, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_119 :
    ltS62_boxOk 2 ⟨991, 999, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_120 :
    ltS62_boxOk 2 ⟨999, 1007, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_121 :
    ltS62_boxOk 2 ⟨1007, 1015, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_122 :
    ltS62_boxOk 2 ⟨1015, 1023, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_123 :
    ltS62_boxOk 2 ⟨1023, 1031, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_124 :
    ltS62_boxOk 2 ⟨1031, 1039, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_125 :
    ltS62_boxOk 2 ⟨1039, 1047, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_126 :
    ltS62_boxOk 2 ⟨1047, 1055, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_127 :
    ltS62_boxOk 2 ⟨1055, 1063, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_128 :
    ltS62_boxOk 2 ⟨1063, 1071, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_129 :
    ltS62_boxOk 2 ⟨1071, 1079, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_130 :
    ltS62_boxOk 2 ⟨1079, 1087, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_131 :
    ltS62_boxOk 2 ⟨1087, 1095, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_132 :
    ltS62_boxOk 2 ⟨1095, 1103, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_133 :
    ltS62_boxOk 2 ⟨1103, 1111, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_134 :
    ltS62_boxOk 2 ⟨1111, 1119, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_135 :
    ltS62_boxOk 2 ⟨1119, 1135, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_136 :
    ltS62_boxOk 2 ⟨1135, 1151, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_137 :
    ltS62_boxOk 2 ⟨1151, 1167, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_138 :
    ltS62_boxOk 2 ⟨1167, 1183, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_139 :
    ltS62_boxOk 2 ⟨1183, 1199, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_140 :
    ltS62_boxOk 2 ⟨1199, 1215, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_141 :
    ltS62_boxOk 2 ⟨1215, 1231, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_142 :
    ltS62_boxOk 2 ⟨1231, 1247, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_143 :
    ltS62_boxOk 2 ⟨1247, 1263, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_144 :
    ltS62_boxOk 2 ⟨1263, 1279, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_145 :
    ltS62_boxOk 2 ⟨1279, 1295, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_146 :
    ltS62_boxOk 2 ⟨1295, 1311, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_147 :
    ltS62_boxOk 2 ⟨1311, 1327, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_148 :
    ltS62_boxOk 2 ⟨1327, 1343, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_149 :
    ltS62_boxOk 2 ⟨1343, 1359, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_150 :
    ltS62_boxOk 2 ⟨1359, 1375, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_151 :
    ltS62_boxOk 2 ⟨1375, 1391, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_152 :
    ltS62_boxOk 2 ⟨1391, 1407, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_153 :
    ltS62_boxOk 2 ⟨1407, 1423, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_154 :
    ltS62_boxOk 2 ⟨1423, 1439, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_155 :
    ltS62_boxOk 2 ⟨1439, 1455, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_156 :
    ltS62_boxOk 2 ⟨1455, 1471, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_157 :
    ltS62_boxOk 2 ⟨1471, 1487, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_158 :
    ltS62_boxOk 2 ⟨1487, 1503, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_159 :
    ltS62_boxOk 2 ⟨1503, 1519, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_160 :
    ltS62_boxOk 2 ⟨1519, 1535, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_161 :
    ltS62_boxOk 2 ⟨1535, 1567, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_162 :
    ltS62_boxOk 2 ⟨1567, 1599, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_163 :
    ltS62_boxOk 2 ⟨1599, 1631, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_164 :
    ltS62_boxOk 2 ⟨1631, 1663, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_165 :
    ltS62_boxOk 2 ⟨1663, 1695, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_166 :
    ltS62_boxOk 2 ⟨1695, 1727, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_167 :
    ltS62_boxOk 2 ⟨1727, 1759, 128, 24, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_168 :
    ltS62_boxOk 2 ⟨1759, 1791, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_169 :
    ltS62_boxOk 2 ⟨1791, 1823, 128, 24, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_170 :
    ltS62_boxOk 2 ⟨1823, 1855, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_171 :
    ltS62_boxOk 2 ⟨1855, 1887, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_172 :
    ltS62_boxOk 2 ⟨1887, 1919, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_173 :
    ltS62_boxOk 2 ⟨1919, 1951, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_174 :
    ltS62_boxOk 2 ⟨1951, 1983, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_175 :
    ltS62_boxOk 2 ⟨1983, 2015, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_176 :
    ltS62_boxOk 2 ⟨2015, 2047, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_177 :
    ltS62_boxOk 2 ⟨2047, 2079, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_178 :
    ltS62_boxOk 2 ⟨2079, 2111, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_179 :
    ltS62_boxOk 2 ⟨2111, 2175, 128, 22, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_180 :
    ltS62_boxOk 2 ⟨2175, 2239, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_181 :
    ltS62_boxOk 2 ⟨2239, 2303, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_182 :
    ltS62_boxOk 2 ⟨2303, 2367, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_183 :
    ltS62_boxOk 2 ⟨2367, 2431, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_184 :
    ltS62_boxOk 2 ⟨2431, 2495, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_185 :
    ltS62_boxOk 2 ⟨2495, 2559, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_186 :
    ltS62_boxOk 2 ⟨2559, 2623, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_187 :
    ltS62_boxOk 2 ⟨2623, 2687, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_188 :
    ltS62_boxOk 2 ⟨2687, 2751, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_189 :
    ltS62_boxOk 2 ⟨2751, 2815, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_190 :
    ltS62_boxOk 2 ⟨2815, 2879, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_191 :
    ltS62_boxOk 2 ⟨2879, 2943, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_192 :
    ltS62_boxOk 2 ⟨2943, 3007, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_193 :
    ltS62_boxOk 2 ⟨3007, 3071, 128, 19, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_194 :
    ltS62_boxOk 2 ⟨3071, 3199, 128, 19, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_195 :
    ltS62_boxOk 2 ⟨3199, 3327, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_196 :
    ltS62_boxOk 2 ⟨3327, 3455, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_197 :
    ltS62_boxOk 2 ⟨3455, 3583, 128, 17, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_198 :
    ltS62_boxOk 2 ⟨3583, 3711, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_199 :
    ltS62_boxOk 2 ⟨3711, 3839, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_200 :
    ltS62_boxOk 2 ⟨3839, 3967, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_201 :
    ltS62_boxOk 2 ⟨3967, 4095, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_202 :
    ltS62_boxOk 2 ⟨4095, 4223, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_203 :
    ltS62_boxOk 2 ⟨4223, 4351, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_204 :
    ltS62_boxOk 2 ⟨4351, 4479, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_205 :
    ltS62_boxOk 2 ⟨4479, 4607, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_206 :
    ltS62_boxOk 2 ⟨4607, 4735, 128, 13, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_207 :
    ltS62_boxOk 2 ⟨4735, 4863, 128, 12, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_208 :
    ltS62_boxOk 2 ⟨4863, 5119, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_209 :
    ltS62_boxOk 2 ⟨5119, 5375, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_210 :
    ltS62_boxOk 2 ⟨5375, 5631, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_211 :
    ltS62_boxOk 2 ⟨5631, 5887, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_212 :
    ltS62_boxOk 2 ⟨5887, 6143, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_213 :
    ltS62_boxOk 2 ⟨6143, 6399, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_214 :
    ltS62_boxOk 2 ⟨6399, 6655, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_215 :
    ltS62_boxOk 2 ⟨6655, 6911, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_216 :
    ltS62_boxOk 2 ⟨6911, 7167, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_217 :
    ltS62_boxOk 2 ⟨7167, 7423, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_218 :
    ltS62_boxOk 2 ⟨7423, 7680, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS62_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      697 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      3 1 (ltS62_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_59 <|
  hr
private theorem ltS62_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      999 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      697 128 (ltS62_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_119 <|
  hr
private theorem ltS62_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      2175 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      999 128 (ltS62_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_179 <|
  hr
private theorem ltS62_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      2175 128 ltS62_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_213 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_214 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_215 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_216 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_217 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS62_sp2_218 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS62_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS62_m11 ltS62_m11Col ltS62_hsI
      2 60 1
      3 1 ltS62_sp2_boxes = true :=
  ltS62_sp2_ok_s0 <|
  ltS62_sp2_ok_s1 <|
  ltS62_sp2_ok_s2 <|
  ltS62_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
