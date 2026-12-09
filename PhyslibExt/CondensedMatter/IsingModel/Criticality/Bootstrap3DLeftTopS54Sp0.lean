/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS54Core

/-!
# Single Spin Chunk 0 for `[0.5140, 0.5145] x [1.38, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS54` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS54_sp2_0 :
    ltS54_boxOk 2 ⟨384, 385, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_1 :
    ltS54_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_2 :
    ltS54_boxOk 2 ⟨387, 391, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_3 :
    ltS54_boxOk 2 ⟨391, 395, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_4 :
    ltS54_boxOk 2 ⟨395, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_5 :
    ltS54_boxOk 2 ⟨399, 403, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_6 :
    ltS54_boxOk 2 ⟨403, 407, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_7 :
    ltS54_boxOk 2 ⟨407, 415, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_8 :
    ltS54_boxOk 2 ⟨415, 423, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_9 :
    ltS54_boxOk 2 ⟨423, 431, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_10 :
    ltS54_boxOk 2 ⟨431, 439, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_11 :
    ltS54_boxOk 2 ⟨439, 447, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_12 :
    ltS54_boxOk 2 ⟨447, 455, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_13 :
    ltS54_boxOk 2 ⟨455, 463, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_14 :
    ltS54_boxOk 2 ⟨463, 471, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_15 :
    ltS54_boxOk 2 ⟨471, 479, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_16 :
    ltS54_boxOk 2 ⟨479, 487, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_17 :
    ltS54_boxOk 2 ⟨487, 495, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_18 :
    ltS54_boxOk 2 ⟨495, 503, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_19 :
    ltS54_boxOk 2 ⟨503, 511, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_20 :
    ltS54_boxOk 2 ⟨511, 519, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_21 :
    ltS54_boxOk 2 ⟨519, 527, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_22 :
    ltS54_boxOk 2 ⟨527, 535, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_23 :
    ltS54_boxOk 2 ⟨535, 543, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_24 :
    ltS54_boxOk 2 ⟨543, 551, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_25 :
    ltS54_boxOk 2 ⟨551, 559, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_26 :
    ltS54_boxOk 2 ⟨559, 567, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_27 :
    ltS54_boxOk 2 ⟨567, 575, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_28 :
    ltS54_boxOk 2 ⟨575, 583, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_29 :
    ltS54_boxOk 2 ⟨583, 591, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_30 :
    ltS54_boxOk 2 ⟨591, 599, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_31 :
    ltS54_boxOk 2 ⟨599, 607, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_32 :
    ltS54_boxOk 2 ⟨607, 615, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_33 :
    ltS54_boxOk 2 ⟨615, 623, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_34 :
    ltS54_boxOk 2 ⟨623, 631, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_35 :
    ltS54_boxOk 2 ⟨631, 635, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_36 :
    ltS54_boxOk 2 ⟨635, 639, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_37 :
    ltS54_boxOk 2 ⟨639, 643, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_38 :
    ltS54_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_39 :
    ltS54_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_40 :
    ltS54_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_41 :
    ltS54_boxOk 2 ⟨655, 659, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_42 :
    ltS54_boxOk 2 ⟨659, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_43 :
    ltS54_boxOk 2 ⟨663, 667, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_44 :
    ltS54_boxOk 2 ⟨667, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_45 :
    ltS54_boxOk 2 ⟨671, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_46 :
    ltS54_boxOk 2 ⟨675, 679, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_47 :
    ltS54_boxOk 2 ⟨679, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_48 :
    ltS54_boxOk 2 ⟨683, 687, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_49 :
    ltS54_boxOk 2 ⟨687, 691, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_50 :
    ltS54_boxOk 2 ⟨691, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_51 :
    ltS54_boxOk 2 ⟨695, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_52 :
    ltS54_boxOk 2 ⟨699, 703, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_53 :
    ltS54_boxOk 2 ⟨703, 705, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_54 :
    ltS54_boxOk 2 ⟨705, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_55 :
    ltS54_boxOk 2 ⟨707, 709, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_56 :
    ltS54_boxOk 2 ⟨709, 711, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_57 :
    ltS54_boxOk 2 ⟨711, 713, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_58 :
    ltS54_boxOk 2 ⟨713, 715, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_59 :
    ltS54_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_60 :
    ltS54_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_61 :
    ltS54_boxOk 2 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_62 :
    ltS54_boxOk 2 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_63 :
    ltS54_boxOk 2 ⟨723, 725, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_64 :
    ltS54_boxOk 2 ⟨725, 727, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_65 :
    ltS54_boxOk 2 ⟨727, 729, 128, 28, 10, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_66 :
    ltS54_boxOk 2 ⟨729, 730, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_67 :
    ltS54_boxOk 2 ⟨730, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_68 :
    ltS54_boxOk 2 ⟨731, 732, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_69 :
    ltS54_boxOk 2 ⟨732, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_70 :
    ltS54_boxOk 2 ⟨733, 734, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_71 :
    ltS54_boxOk 2 ⟨734, 735, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_72 :
    ltS54_boxOk 2 ⟨735, 736, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_73 :
    ltS54_boxOk 2 ⟨736, 737, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_74 :
    ltS54_boxOk 2 ⟨737, 738, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_75 :
    ltS54_boxOk 2 ⟨738, 739, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_76 :
    ltS54_boxOk 2 ⟨739, 740, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_77 :
    ltS54_boxOk 2 ⟨740, 741, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_78 :
    ltS54_boxOk 2 ⟨741, 742, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_79 :
    ltS54_boxOk 2 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_80 :
    ltS54_boxOk 2 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_81 :
    ltS54_boxOk 2 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_82 :
    ltS54_boxOk 2 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_83 :
    ltS54_boxOk 2 ⟨746, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_84 :
    ltS54_boxOk 2 ⟨747, 748, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_85 :
    ltS54_boxOk 2 ⟨748, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_86 :
    ltS54_boxOk 2 ⟨749, 751, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_87 :
    ltS54_boxOk 2 ⟨751, 753, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_88 :
    ltS54_boxOk 2 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_89 :
    ltS54_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_90 :
    ltS54_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_91 :
    ltS54_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_92 :
    ltS54_boxOk 2 ⟨761, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_93 :
    ltS54_boxOk 2 ⟨763, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_94 :
    ltS54_boxOk 2 ⟨765, 767, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_95 :
    ltS54_boxOk 2 ⟨767, 769, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_96 :
    ltS54_boxOk 2 ⟨769, 771, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_97 :
    ltS54_boxOk 2 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_98 :
    ltS54_boxOk 2 ⟨773, 777, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_99 :
    ltS54_boxOk 2 ⟨777, 781, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_100 :
    ltS54_boxOk 2 ⟨781, 785, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_101 :
    ltS54_boxOk 2 ⟨785, 789, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_102 :
    ltS54_boxOk 2 ⟨789, 793, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_103 :
    ltS54_boxOk 2 ⟨793, 797, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_104 :
    ltS54_boxOk 2 ⟨797, 801, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_105 :
    ltS54_boxOk 2 ⟨801, 805, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_106 :
    ltS54_boxOk 2 ⟨805, 809, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_107 :
    ltS54_boxOk 2 ⟨809, 813, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_108 :
    ltS54_boxOk 2 ⟨813, 817, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_109 :
    ltS54_boxOk 2 ⟨817, 821, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_110 :
    ltS54_boxOk 2 ⟨821, 825, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_111 :
    ltS54_boxOk 2 ⟨825, 829, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_112 :
    ltS54_boxOk 2 ⟨829, 833, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_113 :
    ltS54_boxOk 2 ⟨833, 837, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_114 :
    ltS54_boxOk 2 ⟨837, 841, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_115 :
    ltS54_boxOk 2 ⟨841, 849, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_116 :
    ltS54_boxOk 2 ⟨849, 857, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_117 :
    ltS54_boxOk 2 ⟨857, 865, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_118 :
    ltS54_boxOk 2 ⟨865, 873, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_119 :
    ltS54_boxOk 2 ⟨873, 881, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_120 :
    ltS54_boxOk 2 ⟨881, 889, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_121 :
    ltS54_boxOk 2 ⟨889, 897, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_122 :
    ltS54_boxOk 2 ⟨897, 905, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_123 :
    ltS54_boxOk 2 ⟨905, 913, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_124 :
    ltS54_boxOk 2 ⟨913, 921, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_125 :
    ltS54_boxOk 2 ⟨921, 929, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_126 :
    ltS54_boxOk 2 ⟨929, 937, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_127 :
    ltS54_boxOk 2 ⟨937, 945, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_128 :
    ltS54_boxOk 2 ⟨945, 953, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_129 :
    ltS54_boxOk 2 ⟨953, 961, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_130 :
    ltS54_boxOk 2 ⟨961, 969, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_131 :
    ltS54_boxOk 2 ⟨969, 977, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_132 :
    ltS54_boxOk 2 ⟨977, 985, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_133 :
    ltS54_boxOk 2 ⟨985, 993, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_134 :
    ltS54_boxOk 2 ⟨993, 1001, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_135 :
    ltS54_boxOk 2 ⟨1001, 1009, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_136 :
    ltS54_boxOk 2 ⟨1009, 1017, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_137 :
    ltS54_boxOk 2 ⟨1017, 1025, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_138 :
    ltS54_boxOk 2 ⟨1025, 1041, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_139 :
    ltS54_boxOk 2 ⟨1041, 1057, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_140 :
    ltS54_boxOk 2 ⟨1057, 1073, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_141 :
    ltS54_boxOk 2 ⟨1073, 1089, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_142 :
    ltS54_boxOk 2 ⟨1089, 1105, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_143 :
    ltS54_boxOk 2 ⟨1105, 1121, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_144 :
    ltS54_boxOk 2 ⟨1121, 1137, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_145 :
    ltS54_boxOk 2 ⟨1137, 1153, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_146 :
    ltS54_boxOk 2 ⟨1153, 1169, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_147 :
    ltS54_boxOk 2 ⟨1169, 1185, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_148 :
    ltS54_boxOk 2 ⟨1185, 1201, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_149 :
    ltS54_boxOk 2 ⟨1201, 1217, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_150 :
    ltS54_boxOk 2 ⟨1217, 1233, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_151 :
    ltS54_boxOk 2 ⟨1233, 1249, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_152 :
    ltS54_boxOk 2 ⟨1249, 1265, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_153 :
    ltS54_boxOk 2 ⟨1265, 1281, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_154 :
    ltS54_boxOk 2 ⟨1281, 1297, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_155 :
    ltS54_boxOk 2 ⟨1297, 1313, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_156 :
    ltS54_boxOk 2 ⟨1313, 1329, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_157 :
    ltS54_boxOk 2 ⟨1329, 1345, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_158 :
    ltS54_boxOk 2 ⟨1345, 1361, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_159 :
    ltS54_boxOk 2 ⟨1361, 1377, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_160 :
    ltS54_boxOk 2 ⟨1377, 1409, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_161 :
    ltS54_boxOk 2 ⟨1409, 1441, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_162 :
    ltS54_boxOk 2 ⟨1441, 1473, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_163 :
    ltS54_boxOk 2 ⟨1473, 1505, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_164 :
    ltS54_boxOk 2 ⟨1505, 1537, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_165 :
    ltS54_boxOk 2 ⟨1537, 1569, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_166 :
    ltS54_boxOk 2 ⟨1569, 1601, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_167 :
    ltS54_boxOk 2 ⟨1601, 1633, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_168 :
    ltS54_boxOk 2 ⟨1633, 1665, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_169 :
    ltS54_boxOk 2 ⟨1665, 1697, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_170 :
    ltS54_boxOk 2 ⟨1697, 1729, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_171 :
    ltS54_boxOk 2 ⟨1729, 1761, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_172 :
    ltS54_boxOk 2 ⟨1761, 1793, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_173 :
    ltS54_boxOk 2 ⟨1793, 1825, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_174 :
    ltS54_boxOk 2 ⟨1825, 1857, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_175 :
    ltS54_boxOk 2 ⟨1857, 1889, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_176 :
    ltS54_boxOk 2 ⟨1889, 1953, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_177 :
    ltS54_boxOk 2 ⟨1953, 2017, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_178 :
    ltS54_boxOk 2 ⟨2017, 2081, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_179 :
    ltS54_boxOk 2 ⟨2081, 2145, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_180 :
    ltS54_boxOk 2 ⟨2145, 2209, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_181 :
    ltS54_boxOk 2 ⟨2209, 2273, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_182 :
    ltS54_boxOk 2 ⟨2273, 2337, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_183 :
    ltS54_boxOk 2 ⟨2337, 2401, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_184 :
    ltS54_boxOk 2 ⟨2401, 2465, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_185 :
    ltS54_boxOk 2 ⟨2465, 2529, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_186 :
    ltS54_boxOk 2 ⟨2529, 2593, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_187 :
    ltS54_boxOk 2 ⟨2593, 2657, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_188 :
    ltS54_boxOk 2 ⟨2657, 2721, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_189 :
    ltS54_boxOk 2 ⟨2721, 2849, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_190 :
    ltS54_boxOk 2 ⟨2849, 2977, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_191 :
    ltS54_boxOk 2 ⟨2977, 3105, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_192 :
    ltS54_boxOk 2 ⟨3105, 3233, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_193 :
    ltS54_boxOk 2 ⟨3233, 3361, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_194 :
    ltS54_boxOk 2 ⟨3361, 3489, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_195 :
    ltS54_boxOk 2 ⟨3489, 3617, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_196 :
    ltS54_boxOk 2 ⟨3617, 3745, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_197 :
    ltS54_boxOk 2 ⟨3745, 3873, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_198 :
    ltS54_boxOk 2 ⟨3873, 4001, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_199 :
    ltS54_boxOk 2 ⟨4001, 4129, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_200 :
    ltS54_boxOk 2 ⟨4129, 4257, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_201 :
    ltS54_boxOk 2 ⟨4257, 4513, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_202 :
    ltS54_boxOk 2 ⟨4513, 4769, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_203 :
    ltS54_boxOk 2 ⟨4769, 5025, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_204 :
    ltS54_boxOk 2 ⟨5025, 5281, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_205 :
    ltS54_boxOk 2 ⟨5281, 5537, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_206 :
    ltS54_boxOk 2 ⟨5537, 5793, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_207 :
    ltS54_boxOk 2 ⟨5793, 6049, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_208 :
    ltS54_boxOk 2 ⟨6049, 6305, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_209 :
    ltS54_boxOk 2 ⟨6305, 6561, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_210 :
    ltS54_boxOk 2 ⟨6561, 6817, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_211 :
    ltS54_boxOk 2 ⟨6817, 7073, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_212 :
    ltS54_boxOk 2 ⟨7073, 7585, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_213 :
    ltS54_boxOk 2 ⟨7585, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS54_sp2_ok_s0 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      717 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      3 1 (ltS54_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_59 <|
  hr
private theorem ltS54_sp2_ok_s1 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      881 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      717 128 (ltS54_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_119 <|
  hr
private theorem ltS54_sp2_ok_s2 {rest : List EvenFastBox}
    (hr : checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      2145 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      881 128 (ltS54_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_179 <|
  hr
private theorem ltS54_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      2145 128 ltS54_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS54_sp2_213 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS54_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS54_m11 ltS54_m11Col ltS54_hsI
      2 60 1
      3 1 ltS54_sp2_boxes = true :=
  ltS54_sp2_ok_s0 <|
  ltS54_sp2_ok_s1 <|
  ltS54_sp2_ok_s2 <|
  ltS54_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
