/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS41Core

/-!
# Single Spin Chunk 0 for `[0.50975, 0.51050] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS41` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS41_sp2_0 :
    ltS41_boxOk 2 ⟨384, 385, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_1 :
    ltS41_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_2 :
    ltS41_boxOk 2 ⟨387, 391, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_3 :
    ltS41_boxOk 2 ⟨391, 395, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_4 :
    ltS41_boxOk 2 ⟨395, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_5 :
    ltS41_boxOk 2 ⟨399, 403, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_6 :
    ltS41_boxOk 2 ⟨403, 411, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_7 :
    ltS41_boxOk 2 ⟨411, 419, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_8 :
    ltS41_boxOk 2 ⟨419, 427, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_9 :
    ltS41_boxOk 2 ⟨427, 435, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_10 :
    ltS41_boxOk 2 ⟨435, 443, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_11 :
    ltS41_boxOk 2 ⟨443, 451, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_12 :
    ltS41_boxOk 2 ⟨451, 459, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_13 :
    ltS41_boxOk 2 ⟨459, 467, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_14 :
    ltS41_boxOk 2 ⟨467, 475, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_15 :
    ltS41_boxOk 2 ⟨475, 483, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_16 :
    ltS41_boxOk 2 ⟨483, 491, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_17 :
    ltS41_boxOk 2 ⟨491, 499, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_18 :
    ltS41_boxOk 2 ⟨499, 507, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_19 :
    ltS41_boxOk 2 ⟨507, 515, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_20 :
    ltS41_boxOk 2 ⟨515, 523, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_21 :
    ltS41_boxOk 2 ⟨523, 531, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_22 :
    ltS41_boxOk 2 ⟨531, 539, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_23 :
    ltS41_boxOk 2 ⟨539, 547, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_24 :
    ltS41_boxOk 2 ⟨547, 555, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_25 :
    ltS41_boxOk 2 ⟨555, 563, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_26 :
    ltS41_boxOk 2 ⟨563, 571, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_27 :
    ltS41_boxOk 2 ⟨571, 579, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_28 :
    ltS41_boxOk 2 ⟨579, 587, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_29 :
    ltS41_boxOk 2 ⟨587, 595, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_30 :
    ltS41_boxOk 2 ⟨595, 603, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_31 :
    ltS41_boxOk 2 ⟨603, 611, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_32 :
    ltS41_boxOk 2 ⟨611, 619, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_33 :
    ltS41_boxOk 2 ⟨619, 627, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_34 :
    ltS41_boxOk 2 ⟨627, 635, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_35 :
    ltS41_boxOk 2 ⟨635, 643, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_36 :
    ltS41_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_37 :
    ltS41_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_38 :
    ltS41_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_39 :
    ltS41_boxOk 2 ⟨655, 659, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_40 :
    ltS41_boxOk 2 ⟨659, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_41 :
    ltS41_boxOk 2 ⟨663, 667, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_42 :
    ltS41_boxOk 2 ⟨667, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_43 :
    ltS41_boxOk 2 ⟨671, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_44 :
    ltS41_boxOk 2 ⟨675, 679, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_45 :
    ltS41_boxOk 2 ⟨679, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_46 :
    ltS41_boxOk 2 ⟨683, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_47 :
    ltS41_boxOk 2 ⟨687, 691, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_48 :
    ltS41_boxOk 2 ⟨691, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_49 :
    ltS41_boxOk 2 ⟨695, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_50 :
    ltS41_boxOk 2 ⟨699, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_51 :
    ltS41_boxOk 2 ⟨703, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_52 :
    ltS41_boxOk 2 ⟨707, 711, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_53 :
    ltS41_boxOk 2 ⟨711, 713, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_54 :
    ltS41_boxOk 2 ⟨713, 715, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_55 :
    ltS41_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_56 :
    ltS41_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_57 :
    ltS41_boxOk 2 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_58 :
    ltS41_boxOk 2 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_59 :
    ltS41_boxOk 2 ⟨723, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_60 :
    ltS41_boxOk 2 ⟨725, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_61 :
    ltS41_boxOk 2 ⟨727, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_62 :
    ltS41_boxOk 2 ⟨729, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_63 :
    ltS41_boxOk 2 ⟨731, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_64 :
    ltS41_boxOk 2 ⟨733, 735, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_65 :
    ltS41_boxOk 2 ⟨735, 737, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_66 :
    ltS41_boxOk 2 ⟨737, 739, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_67 :
    ltS41_boxOk 2 ⟨739, 741, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_68 :
    ltS41_boxOk 2 ⟨741, 743, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_69 :
    ltS41_boxOk 2 ⟨743, 745, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_70 :
    ltS41_boxOk 2 ⟨745, 747, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_71 :
    ltS41_boxOk 2 ⟨747, 749, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_72 :
    ltS41_boxOk 2 ⟨749, 751, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_73 :
    ltS41_boxOk 2 ⟨751, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_74 :
    ltS41_boxOk 2 ⟨753, 755, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_75 :
    ltS41_boxOk 2 ⟨755, 757, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_76 :
    ltS41_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_77 :
    ltS41_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_78 :
    ltS41_boxOk 2 ⟨761, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_79 :
    ltS41_boxOk 2 ⟨763, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_80 :
    ltS41_boxOk 2 ⟨765, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_81 :
    ltS41_boxOk 2 ⟨767, 769, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_82 :
    ltS41_boxOk 2 ⟨769, 771, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_83 :
    ltS41_boxOk 2 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_84 :
    ltS41_boxOk 2 ⟨773, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_85 :
    ltS41_boxOk 2 ⟨775, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_86 :
    ltS41_boxOk 2 ⟨777, 781, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_87 :
    ltS41_boxOk 2 ⟨781, 785, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_88 :
    ltS41_boxOk 2 ⟨785, 789, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_89 :
    ltS41_boxOk 2 ⟨789, 793, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_90 :
    ltS41_boxOk 2 ⟨793, 797, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_91 :
    ltS41_boxOk 2 ⟨797, 801, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_92 :
    ltS41_boxOk 2 ⟨801, 805, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_93 :
    ltS41_boxOk 2 ⟨805, 809, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_94 :
    ltS41_boxOk 2 ⟨809, 813, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_95 :
    ltS41_boxOk 2 ⟨813, 817, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_96 :
    ltS41_boxOk 2 ⟨817, 821, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_97 :
    ltS41_boxOk 2 ⟨821, 825, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_98 :
    ltS41_boxOk 2 ⟨825, 829, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_99 :
    ltS41_boxOk 2 ⟨829, 833, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_100 :
    ltS41_boxOk 2 ⟨833, 837, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_101 :
    ltS41_boxOk 2 ⟨837, 841, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_102 :
    ltS41_boxOk 2 ⟨841, 849, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_103 :
    ltS41_boxOk 2 ⟨849, 857, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_104 :
    ltS41_boxOk 2 ⟨857, 865, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_105 :
    ltS41_boxOk 2 ⟨865, 873, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_106 :
    ltS41_boxOk 2 ⟨873, 881, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_107 :
    ltS41_boxOk 2 ⟨881, 889, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_108 :
    ltS41_boxOk 2 ⟨889, 897, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_109 :
    ltS41_boxOk 2 ⟨897, 905, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_110 :
    ltS41_boxOk 2 ⟨905, 913, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_111 :
    ltS41_boxOk 2 ⟨913, 921, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_112 :
    ltS41_boxOk 2 ⟨921, 929, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_113 :
    ltS41_boxOk 2 ⟨929, 937, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_114 :
    ltS41_boxOk 2 ⟨937, 945, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_115 :
    ltS41_boxOk 2 ⟨945, 953, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_116 :
    ltS41_boxOk 2 ⟨953, 961, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_117 :
    ltS41_boxOk 2 ⟨961, 969, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_118 :
    ltS41_boxOk 2 ⟨969, 977, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_119 :
    ltS41_boxOk 2 ⟨977, 985, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_120 :
    ltS41_boxOk 2 ⟨985, 993, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_121 :
    ltS41_boxOk 2 ⟨993, 1001, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_122 :
    ltS41_boxOk 2 ⟨1001, 1009, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_123 :
    ltS41_boxOk 2 ⟨1009, 1017, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_124 :
    ltS41_boxOk 2 ⟨1017, 1025, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_125 :
    ltS41_boxOk 2 ⟨1025, 1033, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_126 :
    ltS41_boxOk 2 ⟨1033, 1049, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_127 :
    ltS41_boxOk 2 ⟨1049, 1065, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_128 :
    ltS41_boxOk 2 ⟨1065, 1081, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_129 :
    ltS41_boxOk 2 ⟨1081, 1097, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_130 :
    ltS41_boxOk 2 ⟨1097, 1113, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_131 :
    ltS41_boxOk 2 ⟨1113, 1129, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_132 :
    ltS41_boxOk 2 ⟨1129, 1145, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_133 :
    ltS41_boxOk 2 ⟨1145, 1161, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_134 :
    ltS41_boxOk 2 ⟨1161, 1177, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_135 :
    ltS41_boxOk 2 ⟨1177, 1193, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_136 :
    ltS41_boxOk 2 ⟨1193, 1209, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_137 :
    ltS41_boxOk 2 ⟨1209, 1225, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_138 :
    ltS41_boxOk 2 ⟨1225, 1241, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_139 :
    ltS41_boxOk 2 ⟨1241, 1257, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_140 :
    ltS41_boxOk 2 ⟨1257, 1273, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_141 :
    ltS41_boxOk 2 ⟨1273, 1289, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_142 :
    ltS41_boxOk 2 ⟨1289, 1305, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_143 :
    ltS41_boxOk 2 ⟨1305, 1321, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_144 :
    ltS41_boxOk 2 ⟨1321, 1337, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_145 :
    ltS41_boxOk 2 ⟨1337, 1353, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_146 :
    ltS41_boxOk 2 ⟨1353, 1369, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_147 :
    ltS41_boxOk 2 ⟨1369, 1385, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_148 :
    ltS41_boxOk 2 ⟨1385, 1401, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_149 :
    ltS41_boxOk 2 ⟨1401, 1417, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_150 :
    ltS41_boxOk 2 ⟨1417, 1433, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_151 :
    ltS41_boxOk 2 ⟨1433, 1465, 128, 25, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_152 :
    ltS41_boxOk 2 ⟨1465, 1497, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_153 :
    ltS41_boxOk 2 ⟨1497, 1529, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_154 :
    ltS41_boxOk 2 ⟨1529, 1561, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_155 :
    ltS41_boxOk 2 ⟨1561, 1593, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_156 :
    ltS41_boxOk 2 ⟨1593, 1625, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_157 :
    ltS41_boxOk 2 ⟨1625, 1657, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_158 :
    ltS41_boxOk 2 ⟨1657, 1689, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_159 :
    ltS41_boxOk 2 ⟨1689, 1721, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_160 :
    ltS41_boxOk 2 ⟨1721, 1753, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_161 :
    ltS41_boxOk 2 ⟨1753, 1785, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_162 :
    ltS41_boxOk 2 ⟨1785, 1817, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_163 :
    ltS41_boxOk 2 ⟨1817, 1849, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_164 :
    ltS41_boxOk 2 ⟨1849, 1881, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_165 :
    ltS41_boxOk 2 ⟨1881, 1913, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_166 :
    ltS41_boxOk 2 ⟨1913, 1945, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_167 :
    ltS41_boxOk 2 ⟨1945, 2009, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_168 :
    ltS41_boxOk 2 ⟨2009, 2073, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_169 :
    ltS41_boxOk 2 ⟨2073, 2137, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_170 :
    ltS41_boxOk 2 ⟨2137, 2201, 128, 22, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_171 :
    ltS41_boxOk 2 ⟨2201, 2265, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_172 :
    ltS41_boxOk 2 ⟨2265, 2329, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_173 :
    ltS41_boxOk 2 ⟨2329, 2393, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_174 :
    ltS41_boxOk 2 ⟨2393, 2457, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_175 :
    ltS41_boxOk 2 ⟨2457, 2521, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_176 :
    ltS41_boxOk 2 ⟨2521, 2585, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_177 :
    ltS41_boxOk 2 ⟨2585, 2649, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_178 :
    ltS41_boxOk 2 ⟨2649, 2713, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_179 :
    ltS41_boxOk 2 ⟨2713, 2777, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_180 :
    ltS41_boxOk 2 ⟨2777, 2905, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_181 :
    ltS41_boxOk 2 ⟨2905, 3033, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_182 :
    ltS41_boxOk 2 ⟨3033, 3161, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_183 :
    ltS41_boxOk 2 ⟨3161, 3289, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_184 :
    ltS41_boxOk 2 ⟨3289, 3417, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_185 :
    ltS41_boxOk 2 ⟨3417, 3545, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_186 :
    ltS41_boxOk 2 ⟨3545, 3673, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_187 :
    ltS41_boxOk 2 ⟨3673, 3801, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_188 :
    ltS41_boxOk 2 ⟨3801, 3929, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_189 :
    ltS41_boxOk 2 ⟨3929, 4057, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_190 :
    ltS41_boxOk 2 ⟨4057, 4185, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_191 :
    ltS41_boxOk 2 ⟨4185, 4313, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_192 :
    ltS41_boxOk 2 ⟨4313, 4569, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_193 :
    ltS41_boxOk 2 ⟨4569, 4825, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_194 :
    ltS41_boxOk 2 ⟨4825, 5081, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_195 :
    ltS41_boxOk 2 ⟨5081, 5337, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_196 :
    ltS41_boxOk 2 ⟨5337, 5593, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_197 :
    ltS41_boxOk 2 ⟨5593, 5849, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_198 :
    ltS41_boxOk 2 ⟨5849, 6105, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_199 :
    ltS41_boxOk 2 ⟨6105, 6361, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_200 :
    ltS41_boxOk 2 ⟨6361, 6617, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_201 :
    ltS41_boxOk 2 ⟨6617, 6873, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_202 :
    ltS41_boxOk 2 ⟨6873, 7129, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_203 :
    ltS41_boxOk 2 ⟨7129, 7641, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_204 :
    ltS41_boxOk 2 ⟨7641, 7680, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem ltS41_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      725 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      3 1 (ltS41_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_59 <|
  hr
private theorem ltS41_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      985 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      725 128 (ltS41_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_119 <|
  hr
private theorem ltS41_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      2777 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      985 128 (ltS41_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_179 <|
  hr
private theorem ltS41_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      2777 128 ltS41_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS41_sp2_204 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS41_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS41_m11 ltS41_m11Col ltS41_hsI
      2 60 1
      3 1 ltS41_sp2_boxes = true :=
  ltS41_sp2_ok_s0 <|
  ltS41_sp2_ok_s1 <|
  ltS41_sp2_ok_s2 <|
  ltS41_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
