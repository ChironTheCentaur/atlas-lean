/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftTopS42Core

/-!
# Single Spin Chunk 0 for `[0.51050, 0.51125] x [1.33, inf)` (`P46-C2b-7`)

Even spins `ℓ ∈ [2..2]` for `ltS42` (`Λ = 15`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem ltS42_sp2_0 :
    ltS42_boxOk 2 ⟨384, 385, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_1 :
    ltS42_boxOk 2 ⟨385, 387, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_2 :
    ltS42_boxOk 2 ⟨387, 391, 128, 29, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_3 :
    ltS42_boxOk 2 ⟨391, 395, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_4 :
    ltS42_boxOk 2 ⟨395, 399, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_5 :
    ltS42_boxOk 2 ⟨399, 403, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_6 :
    ltS42_boxOk 2 ⟨403, 411, 128, 29, 9, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_7 :
    ltS42_boxOk 2 ⟨411, 419, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_8 :
    ltS42_boxOk 2 ⟨419, 427, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_9 :
    ltS42_boxOk 2 ⟨427, 435, 128, 29, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_10 :
    ltS42_boxOk 2 ⟨435, 443, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_11 :
    ltS42_boxOk 2 ⟨443, 451, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_12 :
    ltS42_boxOk 2 ⟨451, 459, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_13 :
    ltS42_boxOk 2 ⟨459, 467, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_14 :
    ltS42_boxOk 2 ⟨467, 475, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_15 :
    ltS42_boxOk 2 ⟨475, 483, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_16 :
    ltS42_boxOk 2 ⟨483, 491, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_17 :
    ltS42_boxOk 2 ⟨491, 499, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_18 :
    ltS42_boxOk 2 ⟨499, 507, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_19 :
    ltS42_boxOk 2 ⟨507, 515, 128, 29, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_20 :
    ltS42_boxOk 2 ⟨515, 523, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_21 :
    ltS42_boxOk 2 ⟨523, 531, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_22 :
    ltS42_boxOk 2 ⟨531, 539, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_23 :
    ltS42_boxOk 2 ⟨539, 547, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_24 :
    ltS42_boxOk 2 ⟨547, 555, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_25 :
    ltS42_boxOk 2 ⟨555, 563, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_26 :
    ltS42_boxOk 2 ⟨563, 571, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_27 :
    ltS42_boxOk 2 ⟨571, 579, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_28 :
    ltS42_boxOk 2 ⟨579, 587, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_29 :
    ltS42_boxOk 2 ⟨587, 595, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_30 :
    ltS42_boxOk 2 ⟨595, 603, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_31 :
    ltS42_boxOk 2 ⟨603, 611, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_32 :
    ltS42_boxOk 2 ⟨611, 619, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_33 :
    ltS42_boxOk 2 ⟨619, 627, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_34 :
    ltS42_boxOk 2 ⟨627, 635, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_35 :
    ltS42_boxOk 2 ⟨635, 643, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_36 :
    ltS42_boxOk 2 ⟨643, 647, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_37 :
    ltS42_boxOk 2 ⟨647, 651, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_38 :
    ltS42_boxOk 2 ⟨651, 655, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_39 :
    ltS42_boxOk 2 ⟨655, 659, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_40 :
    ltS42_boxOk 2 ⟨659, 663, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_41 :
    ltS42_boxOk 2 ⟨663, 667, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_42 :
    ltS42_boxOk 2 ⟨667, 671, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_43 :
    ltS42_boxOk 2 ⟨671, 675, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_44 :
    ltS42_boxOk 2 ⟨675, 679, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_45 :
    ltS42_boxOk 2 ⟨679, 683, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_46 :
    ltS42_boxOk 2 ⟨683, 687, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_47 :
    ltS42_boxOk 2 ⟨687, 691, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_48 :
    ltS42_boxOk 2 ⟨691, 695, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_49 :
    ltS42_boxOk 2 ⟨695, 699, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_50 :
    ltS42_boxOk 2 ⟨699, 703, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_51 :
    ltS42_boxOk 2 ⟨703, 707, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_52 :
    ltS42_boxOk 2 ⟨707, 711, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_53 :
    ltS42_boxOk 2 ⟨711, 713, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_54 :
    ltS42_boxOk 2 ⟨713, 715, 128, 28, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_55 :
    ltS42_boxOk 2 ⟨715, 717, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_56 :
    ltS42_boxOk 2 ⟨717, 719, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_57 :
    ltS42_boxOk 2 ⟨719, 721, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_58 :
    ltS42_boxOk 2 ⟨721, 723, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_59 :
    ltS42_boxOk 2 ⟨723, 725, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_60 :
    ltS42_boxOk 2 ⟨725, 727, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_61 :
    ltS42_boxOk 2 ⟨727, 729, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_62 :
    ltS42_boxOk 2 ⟨729, 731, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_63 :
    ltS42_boxOk 2 ⟨731, 733, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_64 :
    ltS42_boxOk 2 ⟨733, 735, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_65 :
    ltS42_boxOk 2 ⟨735, 737, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_66 :
    ltS42_boxOk 2 ⟨737, 738, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_67 :
    ltS42_boxOk 2 ⟨738, 739, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_68 :
    ltS42_boxOk 2 ⟨739, 740, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_69 :
    ltS42_boxOk 2 ⟨740, 741, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_70 :
    ltS42_boxOk 2 ⟨741, 742, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_71 :
    ltS42_boxOk 2 ⟨742, 743, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_72 :
    ltS42_boxOk 2 ⟨743, 744, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_73 :
    ltS42_boxOk 2 ⟨744, 745, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_74 :
    ltS42_boxOk 2 ⟨745, 746, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_75 :
    ltS42_boxOk 2 ⟨746, 747, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_76 :
    ltS42_boxOk 2 ⟨747, 748, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_77 :
    ltS42_boxOk 2 ⟨748, 749, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_78 :
    ltS42_boxOk 2 ⟨749, 750, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_79 :
    ltS42_boxOk 2 ⟨750, 751, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_80 :
    ltS42_boxOk 2 ⟨751, 752, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_81 :
    ltS42_boxOk 2 ⟨752, 753, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_82 :
    ltS42_boxOk 2 ⟨753, 755, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_83 :
    ltS42_boxOk 2 ⟨755, 757, 128, 28, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_84 :
    ltS42_boxOk 2 ⟨757, 759, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_85 :
    ltS42_boxOk 2 ⟨759, 761, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_86 :
    ltS42_boxOk 2 ⟨761, 763, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_87 :
    ltS42_boxOk 2 ⟨763, 765, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_88 :
    ltS42_boxOk 2 ⟨765, 767, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_89 :
    ltS42_boxOk 2 ⟨767, 769, 128, 28, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_90 :
    ltS42_boxOk 2 ⟨769, 771, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_91 :
    ltS42_boxOk 2 ⟨771, 773, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_92 :
    ltS42_boxOk 2 ⟨773, 775, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_93 :
    ltS42_boxOk 2 ⟨775, 777, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_94 :
    ltS42_boxOk 2 ⟨777, 779, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_95 :
    ltS42_boxOk 2 ⟨779, 783, 128, 27, 8, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_96 :
    ltS42_boxOk 2 ⟨783, 787, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_97 :
    ltS42_boxOk 2 ⟨787, 791, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_98 :
    ltS42_boxOk 2 ⟨791, 795, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_99 :
    ltS42_boxOk 2 ⟨795, 799, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_100 :
    ltS42_boxOk 2 ⟨799, 803, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_101 :
    ltS42_boxOk 2 ⟨803, 807, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_102 :
    ltS42_boxOk 2 ⟨807, 811, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_103 :
    ltS42_boxOk 2 ⟨811, 815, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_104 :
    ltS42_boxOk 2 ⟨815, 819, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_105 :
    ltS42_boxOk 2 ⟨819, 823, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_106 :
    ltS42_boxOk 2 ⟨823, 827, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_107 :
    ltS42_boxOk 2 ⟨827, 831, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_108 :
    ltS42_boxOk 2 ⟨831, 835, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_109 :
    ltS42_boxOk 2 ⟨835, 839, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_110 :
    ltS42_boxOk 2 ⟨839, 843, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_111 :
    ltS42_boxOk 2 ⟨843, 851, 128, 27, 7, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_112 :
    ltS42_boxOk 2 ⟨851, 859, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_113 :
    ltS42_boxOk 2 ⟨859, 867, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_114 :
    ltS42_boxOk 2 ⟨867, 875, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_115 :
    ltS42_boxOk 2 ⟨875, 883, 128, 27, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_116 :
    ltS42_boxOk 2 ⟨883, 891, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_117 :
    ltS42_boxOk 2 ⟨891, 899, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_118 :
    ltS42_boxOk 2 ⟨899, 907, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_119 :
    ltS42_boxOk 2 ⟨907, 915, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_120 :
    ltS42_boxOk 2 ⟨915, 923, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_121 :
    ltS42_boxOk 2 ⟨923, 931, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_122 :
    ltS42_boxOk 2 ⟨931, 939, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_123 :
    ltS42_boxOk 2 ⟨939, 947, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_124 :
    ltS42_boxOk 2 ⟨947, 955, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_125 :
    ltS42_boxOk 2 ⟨955, 963, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_126 :
    ltS42_boxOk 2 ⟨963, 971, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_127 :
    ltS42_boxOk 2 ⟨971, 979, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_128 :
    ltS42_boxOk 2 ⟨979, 987, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_129 :
    ltS42_boxOk 2 ⟨987, 995, 128, 27, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_130 :
    ltS42_boxOk 2 ⟨995, 1003, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_131 :
    ltS42_boxOk 2 ⟨1003, 1011, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_132 :
    ltS42_boxOk 2 ⟨1011, 1019, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_133 :
    ltS42_boxOk 2 ⟨1019, 1027, 128, 27, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_134 :
    ltS42_boxOk 2 ⟨1027, 1035, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_135 :
    ltS42_boxOk 2 ⟨1035, 1051, 128, 26, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_136 :
    ltS42_boxOk 2 ⟨1051, 1067, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_137 :
    ltS42_boxOk 2 ⟨1067, 1083, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_138 :
    ltS42_boxOk 2 ⟨1083, 1099, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_139 :
    ltS42_boxOk 2 ⟨1099, 1115, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_140 :
    ltS42_boxOk 2 ⟨1115, 1131, 128, 26, 5, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_141 :
    ltS42_boxOk 2 ⟨1131, 1147, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_142 :
    ltS42_boxOk 2 ⟨1147, 1163, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_143 :
    ltS42_boxOk 2 ⟨1163, 1179, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_144 :
    ltS42_boxOk 2 ⟨1179, 1195, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_145 :
    ltS42_boxOk 2 ⟨1195, 1211, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_146 :
    ltS42_boxOk 2 ⟨1211, 1227, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_147 :
    ltS42_boxOk 2 ⟨1227, 1243, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_148 :
    ltS42_boxOk 2 ⟨1243, 1259, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_149 :
    ltS42_boxOk 2 ⟨1259, 1275, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_150 :
    ltS42_boxOk 2 ⟨1275, 1291, 128, 26, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_151 :
    ltS42_boxOk 2 ⟨1291, 1307, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_152 :
    ltS42_boxOk 2 ⟨1307, 1323, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_153 :
    ltS42_boxOk 2 ⟨1323, 1339, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_154 :
    ltS42_boxOk 2 ⟨1339, 1355, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_155 :
    ltS42_boxOk 2 ⟨1355, 1371, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_156 :
    ltS42_boxOk 2 ⟨1371, 1387, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_157 :
    ltS42_boxOk 2 ⟨1387, 1403, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_158 :
    ltS42_boxOk 2 ⟨1403, 1419, 128, 25, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_159 :
    ltS42_boxOk 2 ⟨1419, 1451, 128, 25, 6, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_160 :
    ltS42_boxOk 2 ⟨1451, 1483, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_161 :
    ltS42_boxOk 2 ⟨1483, 1515, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_162 :
    ltS42_boxOk 2 ⟨1515, 1547, 128, 25, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_163 :
    ltS42_boxOk 2 ⟨1547, 1579, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_164 :
    ltS42_boxOk 2 ⟨1579, 1611, 128, 24, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_165 :
    ltS42_boxOk 2 ⟨1611, 1643, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_166 :
    ltS42_boxOk 2 ⟨1643, 1675, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_167 :
    ltS42_boxOk 2 ⟨1675, 1707, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_168 :
    ltS42_boxOk 2 ⟨1707, 1739, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_169 :
    ltS42_boxOk 2 ⟨1739, 1771, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_170 :
    ltS42_boxOk 2 ⟨1771, 1803, 128, 24, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_171 :
    ltS42_boxOk 2 ⟨1803, 1835, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_172 :
    ltS42_boxOk 2 ⟨1835, 1867, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_173 :
    ltS42_boxOk 2 ⟨1867, 1899, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_174 :
    ltS42_boxOk 2 ⟨1899, 1931, 128, 23, 4, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_175 :
    ltS42_boxOk 2 ⟨1931, 1963, 128, 23, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_176 :
    ltS42_boxOk 2 ⟨1963, 2027, 128, 23, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_177 :
    ltS42_boxOk 2 ⟨2027, 2091, 128, 23, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_178 :
    ltS42_boxOk 2 ⟨2091, 2155, 128, 22, 3, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_179 :
    ltS42_boxOk 2 ⟨2155, 2219, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_180 :
    ltS42_boxOk 2 ⟨2219, 2283, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_181 :
    ltS42_boxOk 2 ⟨2283, 2347, 128, 22, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_182 :
    ltS42_boxOk 2 ⟨2347, 2411, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_183 :
    ltS42_boxOk 2 ⟨2411, 2475, 128, 21, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_184 :
    ltS42_boxOk 2 ⟨2475, 2539, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_185 :
    ltS42_boxOk 2 ⟨2539, 2603, 128, 21, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_186 :
    ltS42_boxOk 2 ⟨2603, 2667, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_187 :
    ltS42_boxOk 2 ⟨2667, 2731, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_188 :
    ltS42_boxOk 2 ⟨2731, 2795, 128, 20, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_189 :
    ltS42_boxOk 2 ⟨2795, 2923, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_190 :
    ltS42_boxOk 2 ⟨2923, 3051, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_191 :
    ltS42_boxOk 2 ⟨3051, 3179, 128, 19, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_192 :
    ltS42_boxOk 2 ⟨3179, 3307, 128, 18, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_193 :
    ltS42_boxOk 2 ⟨3307, 3435, 128, 18, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_194 :
    ltS42_boxOk 2 ⟨3435, 3563, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_195 :
    ltS42_boxOk 2 ⟨3563, 3691, 128, 17, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_196 :
    ltS42_boxOk 2 ⟨3691, 3819, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_197 :
    ltS42_boxOk 2 ⟨3819, 3947, 128, 16, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_198 :
    ltS42_boxOk 2 ⟨3947, 4075, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_199 :
    ltS42_boxOk 2 ⟨4075, 4203, 128, 15, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_200 :
    ltS42_boxOk 2 ⟨4203, 4331, 128, 14, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_201 :
    ltS42_boxOk 2 ⟨4331, 4587, 128, 14, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_202 :
    ltS42_boxOk 2 ⟨4587, 4843, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_203 :
    ltS42_boxOk 2 ⟨4843, 5099, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_204 :
    ltS42_boxOk 2 ⟨5099, 5355, 128, 11, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_205 :
    ltS42_boxOk 2 ⟨5355, 5611, 128, 10, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_206 :
    ltS42_boxOk 2 ⟨5611, 5867, 128, 9, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_207 :
    ltS42_boxOk 2 ⟨5867, 6123, 128, 8, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_208 :
    ltS42_boxOk 2 ⟨6123, 6379, 128, 7, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_209 :
    ltS42_boxOk 2 ⟨6379, 6635, 128, 6, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_210 :
    ltS42_boxOk 2 ⟨6635, 6891, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_211 :
    ltS42_boxOk 2 ⟨6891, 7147, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_212 :
    ltS42_boxOk 2 ⟨7147, 7659, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_213 :
    ltS42_boxOk 2 ⟨7659, 7680, 128, 1, 0, 0⟩ = true := by
  decide +kernel
private theorem ltS42_sp2_ok_s0 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      725 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      3 1 (ltS42_sp2_boxes_c0 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_0 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_1 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_2 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_3 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_4 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_5 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_6 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_7 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_8 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_9 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_10 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_11 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_12 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_13 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_14 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_15 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_16 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_17 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_18 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_19 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_20 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_21 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_22 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_23 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_24 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_25 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_26 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_27 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_28 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_29 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_30 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_31 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_32 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_33 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_34 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_35 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_36 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_37 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_38 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_39 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_40 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_41 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_42 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_43 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_44 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_45 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_46 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_47 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_48 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_49 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_50 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_51 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_52 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_53 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_54 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_55 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_56 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_57 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_58 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_59 <|
  hr
private theorem ltS42_sp2_ok_s1 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      915 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      725 128 (ltS42_sp2_boxes_c1 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_60 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_61 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_62 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_63 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_64 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_65 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_66 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_67 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_68 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_69 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_70 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_71 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_72 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_73 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_74 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_75 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_76 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_77 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_78 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_79 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_80 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_81 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_82 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_83 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_84 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_85 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_86 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_87 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_88 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_89 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_90 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_91 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_92 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_93 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_94 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_95 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_96 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_97 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_98 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_99 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_100 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_101 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_102 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_103 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_104 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_105 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_106 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_107 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_108 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_109 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_110 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_111 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_112 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_113 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_114 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_115 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_116 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_117 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_118 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_119 <|
  hr
private theorem ltS42_sp2_ok_s2 {rest : List EvenFastBox}
    (hr :
      checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      2219 128 rest = true) :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      915 128 (ltS42_sp2_boxes_c2 ++ rest) = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_120 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_121 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_122 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_123 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_124 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_125 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_126 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_127 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_128 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_129 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_130 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_131 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_132 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_133 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_134 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_135 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_136 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_137 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_138 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_139 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_140 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_141 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_142 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_143 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_144 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_145 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_146 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_147 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_148 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_149 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_150 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_151 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_152 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_153 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_154 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_155 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_156 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_157 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_158 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_159 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_160 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_161 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_162 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_163 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_164 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_165 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_166 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_167 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_168 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_169 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_170 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_171 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_172 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_173 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_174 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_175 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_176 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_177 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_178 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_179 <|
  hr
private theorem ltS42_sp2_ok_last :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      2219 128 ltS42_sp2_boxes_c3 = true :=
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_180 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_181 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_182 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_183 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_184 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_185 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_186 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_187 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_188 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_189 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_190 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_191 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_192 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_193 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_194 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_195 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_196 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_197 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_198 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_199 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_200 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_201 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_202 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_203 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_204 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_205 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_206 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_207 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_208 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_209 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_210 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_211 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_212 <|
  checkSingleSpinBoxesFast_cons (by decide) (by decide) ltS42_sp2_213 <|
  checkSingleSpinBoxesFast_nil (by decide)
theorem ltS42_sp2_ok :
    checkSingleSpinBoxesFast s35_scale 15 s35_sqrt2I
      ltS42_m11 ltS42_m11Col ltS42_hsI
      2 60 1
      3 1 ltS42_sp2_boxes = true :=
  ltS42_sp2_ok_s0 <|
  ltS42_sp2_ok_s1 <|
  ltS42_sp2_ok_s2 <|
  ltS42_sp2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
