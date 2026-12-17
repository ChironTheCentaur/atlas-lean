/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL02Core

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.385375,1.386313]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b5bl_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_02_ev4_0 :
    b5bl_02_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_1 :
    b5bl_02_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_2 :
    b5bl_02_evBoxOk 4 ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_3 :
    b5bl_02_evBoxOk 4 ⟨647, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_4 :
    b5bl_02_evBoxOk 4 ⟨651, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_5 :
    b5bl_02_evBoxOk 4 ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_6 :
    b5bl_02_evBoxOk 4 ⟨659, 661, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_7 :
    b5bl_02_evBoxOk 4 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_8 :
    b5bl_02_evBoxOk 4 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_9 :
    b5bl_02_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_10 :
    b5bl_02_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_11 :
    b5bl_02_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_12 :
    b5bl_02_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_13 :
    b5bl_02_evBoxOk 4 ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_14 :
    b5bl_02_evBoxOk 4 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_15 :
    b5bl_02_evBoxOk 4 ⟨677, 678, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_16 :
    b5bl_02_evBoxOk 4 ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_17 :
    b5bl_02_evBoxOk 4 ⟨679, 680, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_18 :
    b5bl_02_evBoxOk 4 ⟨680, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_19 :
    b5bl_02_evBoxOk 4 ⟨681, 682, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_20 :
    b5bl_02_evBoxOk 4 ⟨682, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_21 :
    b5bl_02_evBoxOk 4 ⟨683, 684, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_22 :
    b5bl_02_evBoxOk 4 ⟨684, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_23 :
    b5bl_02_evBoxOk 4 ⟨685, 686, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_24 :
    b5bl_02_evBoxOk 4 ⟨686, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_25 :
    b5bl_02_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_26 :
    b5bl_02_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_27 :
    b5bl_02_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_28 :
    b5bl_02_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_29 :
    b5bl_02_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_30 :
    b5bl_02_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_31 :
    b5bl_02_evBoxOk 4 ⟨693, 695, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_32 :
    b5bl_02_evBoxOk 4 ⟨695, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_33 :
    b5bl_02_evBoxOk 4 ⟨697, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_34 :
    b5bl_02_evBoxOk 4 ⟨699, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_35 :
    b5bl_02_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_36 :
    b5bl_02_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_37 :
    b5bl_02_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_38 :
    b5bl_02_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_39 :
    b5bl_02_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_40 :
    b5bl_02_evBoxOk 4 ⟨711, 713, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_41 :
    b5bl_02_evBoxOk 4 ⟨713, 715, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_42 :
    b5bl_02_evBoxOk 4 ⟨715, 717, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_43 :
    b5bl_02_evBoxOk 4 ⟨717, 719, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_44 :
    b5bl_02_evBoxOk 4 ⟨719, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_45 :
    b5bl_02_evBoxOk 4 ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_46 :
    b5bl_02_evBoxOk 4 ⟨727, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_47 :
    b5bl_02_evBoxOk 4 ⟨731, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_48 :
    b5bl_02_evBoxOk 4 ⟨735, 739, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_49 :
    b5bl_02_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_50 :
    b5bl_02_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_51 :
    b5bl_02_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_52 :
    b5bl_02_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_53 :
    b5bl_02_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_54 :
    b5bl_02_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_55 :
    b5bl_02_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_56 :
    b5bl_02_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_57 :
    b5bl_02_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_58 :
    b5bl_02_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_59 :
    b5bl_02_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_60 :
    b5bl_02_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_61 :
    b5bl_02_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_62 :
    b5bl_02_evBoxOk 4 ⟨791, 795, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_63 :
    b5bl_02_evBoxOk 4 ⟨795, 799, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_64 :
    b5bl_02_evBoxOk 4 ⟨799, 803, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_65 :
    b5bl_02_evBoxOk 4 ⟨803, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_66 :
    b5bl_02_evBoxOk 4 ⟨807, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_67 :
    b5bl_02_evBoxOk 4 ⟨811, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_68 :
    b5bl_02_evBoxOk 4 ⟨815, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_69 :
    b5bl_02_evBoxOk 4 ⟨819, 823, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_70 :
    b5bl_02_evBoxOk 4 ⟨823, 825, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_71 :
    b5bl_02_evBoxOk 4 ⟨825, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_72 :
    b5bl_02_evBoxOk 4 ⟨827, 829, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_73 :
    b5bl_02_evBoxOk 4 ⟨829, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_74 :
    b5bl_02_evBoxOk 4 ⟨831, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_75 :
    b5bl_02_evBoxOk 4 ⟨833, 835, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_76 :
    b5bl_02_evBoxOk 4 ⟨835, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_77 :
    b5bl_02_evBoxOk 4 ⟨837, 839, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_78 :
    b5bl_02_evBoxOk 4 ⟨839, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_79 :
    b5bl_02_evBoxOk 4 ⟨841, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_80 :
    b5bl_02_evBoxOk 4 ⟨843, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_81 :
    b5bl_02_evBoxOk 4 ⟨845, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_82 :
    b5bl_02_evBoxOk 4 ⟨847, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_83 :
    b5bl_02_evBoxOk 4 ⟨849, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_84 :
    b5bl_02_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_85 :
    b5bl_02_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_86 :
    b5bl_02_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_87 :
    b5bl_02_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_88 :
    b5bl_02_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_89 :
    b5bl_02_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_90 :
    b5bl_02_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_91 :
    b5bl_02_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_92 :
    b5bl_02_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_93 :
    b5bl_02_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_94 :
    b5bl_02_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_95 :
    b5bl_02_evBoxOk 4 ⟨873, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_96 :
    b5bl_02_evBoxOk 4 ⟨875, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_97 :
    b5bl_02_evBoxOk 4 ⟨877, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_98 :
    b5bl_02_evBoxOk 4 ⟨879, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_99 :
    b5bl_02_evBoxOk 4 ⟨881, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_100 :
    b5bl_02_evBoxOk 4 ⟨883, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_101 :
    b5bl_02_evBoxOk 4 ⟨885, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_102 :
    b5bl_02_evBoxOk 4 ⟨887, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_103 :
    b5bl_02_evBoxOk 4 ⟨889, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_104 :
    b5bl_02_evBoxOk 4 ⟨891, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_105 :
    b5bl_02_evBoxOk 4 ⟨893, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_106 :
    b5bl_02_evBoxOk 4 ⟨895, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_107 :
    b5bl_02_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_108 :
    b5bl_02_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_109 :
    b5bl_02_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_110 :
    b5bl_02_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_111 :
    b5bl_02_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_112 :
    b5bl_02_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_113 :
    b5bl_02_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_114 :
    b5bl_02_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_115 :
    b5bl_02_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_116 :
    b5bl_02_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_117 :
    b5bl_02_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_118 :
    b5bl_02_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_119 :
    b5bl_02_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_120 :
    b5bl_02_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_121 :
    b5bl_02_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_122 :
    b5bl_02_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_123 :
    b5bl_02_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_124 :
    b5bl_02_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_125 :
    b5bl_02_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_126 :
    b5bl_02_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_127 :
    b5bl_02_evBoxOk 4 ⟨937, 939, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_128 :
    b5bl_02_evBoxOk 4 ⟨939, 941, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_129 :
    b5bl_02_evBoxOk 4 ⟨941, 943, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_130 :
    b5bl_02_evBoxOk 4 ⟨943, 945, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_131 :
    b5bl_02_evBoxOk 4 ⟨945, 947, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_132 :
    b5bl_02_evBoxOk 4 ⟨947, 949, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_133 :
    b5bl_02_evBoxOk 4 ⟨949, 951, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_134 :
    b5bl_02_evBoxOk 4 ⟨951, 953, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_135 :
    b5bl_02_evBoxOk 4 ⟨953, 954, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_136 :
    b5bl_02_evBoxOk 4 ⟨954, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_137 :
    b5bl_02_evBoxOk 4 ⟨955, 956, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_138 :
    b5bl_02_evBoxOk 4 ⟨956, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_139 :
    b5bl_02_evBoxOk 4 ⟨957, 958, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_140 :
    b5bl_02_evBoxOk 4 ⟨958, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_141 :
    b5bl_02_evBoxOk 4 ⟨959, 960, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_142 :
    b5bl_02_evBoxOk 4 ⟨960, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_143 :
    b5bl_02_evBoxOk 4 ⟨961, 962, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_144 :
    b5bl_02_evBoxOk 4 ⟨962, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_145 :
    b5bl_02_evBoxOk 4 ⟨963, 964, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_146 :
    b5bl_02_evBoxOk 4 ⟨964, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_147 :
    b5bl_02_evBoxOk 4 ⟨965, 966, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_148 :
    b5bl_02_evBoxOk 4 ⟨966, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_149 :
    b5bl_02_evBoxOk 4 ⟨967, 968, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_150 :
    b5bl_02_evBoxOk 4 ⟨968, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_151 :
    b5bl_02_evBoxOk 4 ⟨969, 970, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_152 :
    b5bl_02_evBoxOk 4 ⟨970, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_153 :
    b5bl_02_evBoxOk 4 ⟨971, 972, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_154 :
    b5bl_02_evBoxOk 4 ⟨972, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_155 :
    b5bl_02_evBoxOk 4 ⟨973, 974, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_156 :
    b5bl_02_evBoxOk 4 ⟨974, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_157 :
    b5bl_02_evBoxOk 4 ⟨975, 976, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_158 :
    b5bl_02_evBoxOk 4 ⟨976, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_159 :
    b5bl_02_evBoxOk 4 ⟨977, 978, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_160 :
    b5bl_02_evBoxOk 4 ⟨978, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_161 :
    b5bl_02_evBoxOk 4 ⟨979, 980, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_162 :
    b5bl_02_evBoxOk 4 ⟨980, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_163 :
    b5bl_02_evBoxOk 4 ⟨981, 982, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_164 :
    b5bl_02_evBoxOk 4 ⟨982, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_165 :
    b5bl_02_evBoxOk 4 ⟨983, 984, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_166 :
    b5bl_02_evBoxOk 4 ⟨984, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_167 :
    b5bl_02_evBoxOk 4 ⟨985, 986, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_168 :
    b5bl_02_evBoxOk 4 ⟨986, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_169 :
    b5bl_02_evBoxOk 4 ⟨987, 988, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_170 :
    b5bl_02_evBoxOk 4 ⟨988, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_171 :
    b5bl_02_evBoxOk 4 ⟨989, 990, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_172 :
    b5bl_02_evBoxOk 4 ⟨990, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_173 :
    b5bl_02_evBoxOk 4 ⟨991, 992, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_174 :
    b5bl_02_evBoxOk 4 ⟨992, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_175 :
    b5bl_02_evBoxOk 4 ⟨993, 994, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_176 :
    b5bl_02_evBoxOk 4 ⟨994, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_177 :
    b5bl_02_evBoxOk 4 ⟨995, 996, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_178 :
    b5bl_02_evBoxOk 4 ⟨996, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_179 :
    b5bl_02_evBoxOk 4 ⟨997, 998, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_180 :
    b5bl_02_evBoxOk 4 ⟨998, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_181 :
    b5bl_02_evBoxOk 4 ⟨999, 1000, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_182 :
    b5bl_02_evBoxOk 4 ⟨1000, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_183 :
    b5bl_02_evBoxOk 4 ⟨1001, 1002, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_184 :
    b5bl_02_evBoxOk 4 ⟨1002, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_185 :
    b5bl_02_evBoxOk 4 ⟨1003, 1004, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_186 :
    b5bl_02_evBoxOk 4 ⟨1004, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_187 :
    b5bl_02_evBoxOk 4 ⟨1005, 1006, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_188 :
    b5bl_02_evBoxOk 4 ⟨1006, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_189 :
    b5bl_02_evBoxOk 4 ⟨1007, 1008, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_190 :
    b5bl_02_evBoxOk 4 ⟨1008, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_191 :
    b5bl_02_evBoxOk 4 ⟨1009, 1010, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_192 :
    b5bl_02_evBoxOk 4 ⟨1010, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_193 :
    b5bl_02_evBoxOk 4 ⟨1011, 1012, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_194 :
    b5bl_02_evBoxOk 4 ⟨1012, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_195 :
    b5bl_02_evBoxOk 4 ⟨1013, 1015, 128, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_196 :
    b5bl_02_evBoxOk 4 ⟨1015, 1017, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_197 :
    b5bl_02_evBoxOk 4 ⟨1017, 1019, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_198 :
    b5bl_02_evBoxOk 4 ⟨1019, 1021, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_199 :
    b5bl_02_evBoxOk 4 ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_200 :
    b5bl_02_evBoxOk 4 ⟨1023, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_201 :
    b5bl_02_evBoxOk 4 ⟨1025, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_202 :
    b5bl_02_evBoxOk 4 ⟨1027, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_203 :
    b5bl_02_evBoxOk 4 ⟨1029, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_204 :
    b5bl_02_evBoxOk 4 ⟨1031, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_205 :
    b5bl_02_evBoxOk 4 ⟨1033, 1035, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_206 :
    b5bl_02_evBoxOk 4 ⟨1035, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_207 :
    b5bl_02_evBoxOk 4 ⟨1037, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_208 :
    b5bl_02_evBoxOk 4 ⟨1039, 1041, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_209 :
    b5bl_02_evBoxOk 4 ⟨1041, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_210 :
    b5bl_02_evBoxOk 4 ⟨1043, 1045, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_211 :
    b5bl_02_evBoxOk 4 ⟨1045, 1047, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_212 :
    b5bl_02_evBoxOk 4 ⟨1047, 1049, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_213 :
    b5bl_02_evBoxOk 4 ⟨1049, 1051, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_214 :
    b5bl_02_evBoxOk 4 ⟨1051, 1053, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_215 :
    b5bl_02_evBoxOk 4 ⟨1053, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_216 :
    b5bl_02_evBoxOk 4 ⟨1055, 1057, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_217 :
    b5bl_02_evBoxOk 4 ⟨1057, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_218 :
    b5bl_02_evBoxOk 4 ⟨1059, 1061, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_219 :
    b5bl_02_evBoxOk 4 ⟨1061, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_220 :
    b5bl_02_evBoxOk 4 ⟨1063, 1065, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_221 :
    b5bl_02_evBoxOk 4 ⟨1065, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_222 :
    b5bl_02_evBoxOk 4 ⟨1067, 1069, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_223 :
    b5bl_02_evBoxOk 4 ⟨1069, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_224 :
    b5bl_02_evBoxOk 4 ⟨1071, 1073, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_225 :
    b5bl_02_evBoxOk 4 ⟨1073, 1075, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_226 :
    b5bl_02_evBoxOk 4 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_227 :
    b5bl_02_evBoxOk 4 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_228 :
    b5bl_02_evBoxOk 4 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_229 :
    b5bl_02_evBoxOk 4 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_230 :
    b5bl_02_evBoxOk 4 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_231 :
    b5bl_02_evBoxOk 4 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_232 :
    b5bl_02_evBoxOk 4 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_233 :
    b5bl_02_evBoxOk 4 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_234 :
    b5bl_02_evBoxOk 4 ⟨1091, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_235 :
    b5bl_02_evBoxOk 4 ⟨1093, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_236 :
    b5bl_02_evBoxOk 4 ⟨1095, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_237 :
    b5bl_02_evBoxOk 4 ⟨1097, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_238 :
    b5bl_02_evBoxOk 4 ⟨1099, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_239 :
    b5bl_02_evBoxOk 4 ⟨1101, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_240 :
    b5bl_02_evBoxOk 4 ⟨1103, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_241 :
    b5bl_02_evBoxOk 4 ⟨1105, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_242 :
    b5bl_02_evBoxOk 4 ⟨1107, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_243 :
    b5bl_02_evBoxOk 4 ⟨1109, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_244 :
    b5bl_02_evBoxOk 4 ⟨1111, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_245 :
    b5bl_02_evBoxOk 4 ⟨1113, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_246 :
    b5bl_02_evBoxOk 4 ⟨1115, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_247 :
    b5bl_02_evBoxOk 4 ⟨1117, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_248 :
    b5bl_02_evBoxOk 4 ⟨1119, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_249 :
    b5bl_02_evBoxOk 4 ⟨1121, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_250 :
    b5bl_02_evBoxOk 4 ⟨1123, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_251 :
    b5bl_02_evBoxOk 4 ⟨1125, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_252 :
    b5bl_02_evBoxOk 4 ⟨1127, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_253 :
    b5bl_02_evBoxOk 4 ⟨1129, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_254 :
    b5bl_02_evBoxOk 4 ⟨1131, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_255 :
    b5bl_02_evBoxOk 4 ⟨1133, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_256 :
    b5bl_02_evBoxOk 4 ⟨1135, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_257 :
    b5bl_02_evBoxOk 4 ⟨1137, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_258 :
    b5bl_02_evBoxOk 4 ⟨1139, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_259 :
    b5bl_02_evBoxOk 4 ⟨1141, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_260 :
    b5bl_02_evBoxOk 4 ⟨1143, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_261 :
    b5bl_02_evBoxOk 4 ⟨1145, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_262 :
    b5bl_02_evBoxOk 4 ⟨1147, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_263 :
    b5bl_02_evBoxOk 4 ⟨1149, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_264 :
    b5bl_02_evBoxOk 4 ⟨1151, 1155, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_265 :
    b5bl_02_evBoxOk 4 ⟨1155, 1159, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_266 :
    b5bl_02_evBoxOk 4 ⟨1159, 1163, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_267 :
    b5bl_02_evBoxOk 4 ⟨1163, 1167, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_268 :
    b5bl_02_evBoxOk 4 ⟨1167, 1171, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_269 :
    b5bl_02_evBoxOk 4 ⟨1171, 1175, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_270 :
    b5bl_02_evBoxOk 4 ⟨1175, 1179, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_271 :
    b5bl_02_evBoxOk 4 ⟨1179, 1183, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_272 :
    b5bl_02_evBoxOk 4 ⟨1183, 1187, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_273 :
    b5bl_02_evBoxOk 4 ⟨1187, 1191, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_274 :
    b5bl_02_evBoxOk 4 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_275 :
    b5bl_02_evBoxOk 4 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_276 :
    b5bl_02_evBoxOk 4 ⟨1199, 1203, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_277 :
    b5bl_02_evBoxOk 4 ⟨1203, 1207, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_278 :
    b5bl_02_evBoxOk 4 ⟨1207, 1211, 128, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_279 :
    b5bl_02_evBoxOk 4 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_280 :
    b5bl_02_evBoxOk 4 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_281 :
    b5bl_02_evBoxOk 4 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_282 :
    b5bl_02_evBoxOk 4 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_283 :
    b5bl_02_evBoxOk 4 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_284 :
    b5bl_02_evBoxOk 4 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_285 :
    b5bl_02_evBoxOk 4 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_286 :
    b5bl_02_evBoxOk 4 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_287 :
    b5bl_02_evBoxOk 4 ⟨1227, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_288 :
    b5bl_02_evBoxOk 4 ⟨1229, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_289 :
    b5bl_02_evBoxOk 4 ⟨1231, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_290 :
    b5bl_02_evBoxOk 4 ⟨1233, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_291 :
    b5bl_02_evBoxOk 4 ⟨1235, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_292 :
    b5bl_02_evBoxOk 4 ⟨1237, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_293 :
    b5bl_02_evBoxOk 4 ⟨1239, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_294 :
    b5bl_02_evBoxOk 4 ⟨1241, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_295 :
    b5bl_02_evBoxOk 4 ⟨1243, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_296 :
    b5bl_02_evBoxOk 4 ⟨1245, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_297 :
    b5bl_02_evBoxOk 4 ⟨1247, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_298 :
    b5bl_02_evBoxOk 4 ⟨1249, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_299 :
    b5bl_02_evBoxOk 4 ⟨1251, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_300 :
    b5bl_02_evBoxOk 4 ⟨1253, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_301 :
    b5bl_02_evBoxOk 4 ⟨1255, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_302 :
    b5bl_02_evBoxOk 4 ⟨1257, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_303 :
    b5bl_02_evBoxOk 4 ⟨1259, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_304 :
    b5bl_02_evBoxOk 4 ⟨1261, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_305 :
    b5bl_02_evBoxOk 4 ⟨1263, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_306 :
    b5bl_02_evBoxOk 4 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_307 :
    b5bl_02_evBoxOk 4 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_308 :
    b5bl_02_evBoxOk 4 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_309 :
    b5bl_02_evBoxOk 4 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_310 :
    b5bl_02_evBoxOk 4 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_311 :
    b5bl_02_evBoxOk 4 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_312 :
    b5bl_02_evBoxOk 4 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_313 :
    b5bl_02_evBoxOk 4 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_314 :
    b5bl_02_evBoxOk 4 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_315 :
    b5bl_02_evBoxOk 4 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_316 :
    b5bl_02_evBoxOk 4 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_317 :
    b5bl_02_evBoxOk 4 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_318 :
    b5bl_02_evBoxOk 4 ⟨1289, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_319 :
    b5bl_02_evBoxOk 4 ⟨1291, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_320 :
    b5bl_02_evBoxOk 4 ⟨1293, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_321 :
    b5bl_02_evBoxOk 4 ⟨1295, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_322 :
    b5bl_02_evBoxOk 4 ⟨1297, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_323 :
    b5bl_02_evBoxOk 4 ⟨1299, 1301, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_324 :
    b5bl_02_evBoxOk 4 ⟨1301, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_325 :
    b5bl_02_evBoxOk 4 ⟨1303, 1305, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_326 :
    b5bl_02_evBoxOk 4 ⟨1305, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_327 :
    b5bl_02_evBoxOk 4 ⟨1307, 1309, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_328 :
    b5bl_02_evBoxOk 4 ⟨1309, 1311, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_329 :
    b5bl_02_evBoxOk 4 ⟨1311, 1313, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_330 :
    b5bl_02_evBoxOk 4 ⟨1313, 1315, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_331 :
    b5bl_02_evBoxOk 4 ⟨1315, 1317, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_332 :
    b5bl_02_evBoxOk 4 ⟨1317, 1319, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_333 :
    b5bl_02_evBoxOk 4 ⟨1319, 1321, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_334 :
    b5bl_02_evBoxOk 4 ⟨1321, 1323, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_335 :
    b5bl_02_evBoxOk 4 ⟨1323, 1325, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_336 :
    b5bl_02_evBoxOk 4 ⟨1325, 1327, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_337 :
    b5bl_02_evBoxOk 4 ⟨1327, 1329, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_338 :
    b5bl_02_evBoxOk 4 ⟨1329, 1331, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_339 :
    b5bl_02_evBoxOk 4 ⟨1331, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_340 :
    b5bl_02_evBoxOk 4 ⟨1333, 1335, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_341 :
    b5bl_02_evBoxOk 4 ⟨1335, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_342 :
    b5bl_02_evBoxOk 4 ⟨1337, 1339, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_343 :
    b5bl_02_evBoxOk 4 ⟨1339, 1341, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_344 :
    b5bl_02_evBoxOk 4 ⟨1341, 1343, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_345 :
    b5bl_02_evBoxOk 4 ⟨1343, 1345, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_346 :
    b5bl_02_evBoxOk 4 ⟨1345, 1347, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_347 :
    b5bl_02_evBoxOk 4 ⟨1347, 1349, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_348 :
    b5bl_02_evBoxOk 4 ⟨1349, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_349 :
    b5bl_02_evBoxOk 4 ⟨1351, 1353, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_350 :
    b5bl_02_evBoxOk 4 ⟨1353, 1355, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_351 :
    b5bl_02_evBoxOk 4 ⟨1355, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_352 :
    b5bl_02_evBoxOk 4 ⟨1357, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_353 :
    b5bl_02_evBoxOk 4 ⟨1359, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_354 :
    b5bl_02_evBoxOk 4 ⟨1361, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_355 :
    b5bl_02_evBoxOk 4 ⟨1363, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_356 :
    b5bl_02_evBoxOk 4 ⟨1365, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_357 :
    b5bl_02_evBoxOk 4 ⟨1367, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_358 :
    b5bl_02_evBoxOk 4 ⟨1369, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_359 :
    b5bl_02_evBoxOk 4 ⟨1371, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_360 :
    b5bl_02_evBoxOk 4 ⟨1373, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_361 :
    b5bl_02_evBoxOk 4 ⟨1375, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_362 :
    b5bl_02_evBoxOk 4 ⟨1377, 1379, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_363 :
    b5bl_02_evBoxOk 4 ⟨1379, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_364 :
    b5bl_02_evBoxOk 4 ⟨1381, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_365 :
    b5bl_02_evBoxOk 4 ⟨1383, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_366 :
    b5bl_02_evBoxOk 4 ⟨1385, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_367 :
    b5bl_02_evBoxOk 4 ⟨1387, 1391, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_368 :
    b5bl_02_evBoxOk 4 ⟨1391, 1395, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_369 :
    b5bl_02_evBoxOk 4 ⟨1395, 1399, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_370 :
    b5bl_02_evBoxOk 4 ⟨1399, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_371 :
    b5bl_02_evBoxOk 4 ⟨1403, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_372 :
    b5bl_02_evBoxOk 4 ⟨1407, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_373 :
    b5bl_02_evBoxOk 4 ⟨1411, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_374 :
    b5bl_02_evBoxOk 4 ⟨1415, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_375 :
    b5bl_02_evBoxOk 4 ⟨1419, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_376 :
    b5bl_02_evBoxOk 4 ⟨1423, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_377 :
    b5bl_02_evBoxOk 4 ⟨1427, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_378 :
    b5bl_02_evBoxOk 4 ⟨1431, 1435, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_379 :
    b5bl_02_evBoxOk 4 ⟨1435, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_380 :
    b5bl_02_evBoxOk 4 ⟨1439, 1443, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_381 :
    b5bl_02_evBoxOk 4 ⟨1443, 1447, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_382 :
    b5bl_02_evBoxOk 4 ⟨1447, 1451, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_383 :
    b5bl_02_evBoxOk 4 ⟨1451, 1455, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_384 :
    b5bl_02_evBoxOk 4 ⟨1455, 1459, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_385 :
    b5bl_02_evBoxOk 4 ⟨1459, 1463, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_386 :
    b5bl_02_evBoxOk 4 ⟨1463, 1467, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_387 :
    b5bl_02_evBoxOk 4 ⟨1467, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_388 :
    b5bl_02_evBoxOk 4 ⟨1471, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_389 :
    b5bl_02_evBoxOk 4 ⟨1475, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_390 :
    b5bl_02_evBoxOk 4 ⟨1479, 1487, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_391 :
    b5bl_02_evBoxOk 4 ⟨1487, 1495, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_392 :
    b5bl_02_evBoxOk 4 ⟨1495, 1503, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_393 :
    b5bl_02_evBoxOk 4 ⟨1503, 1511, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_394 :
    b5bl_02_evBoxOk 4 ⟨1511, 1519, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_395 :
    b5bl_02_evBoxOk 4 ⟨1519, 1527, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_396 :
    b5bl_02_evBoxOk 4 ⟨1527, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_397 :
    b5bl_02_evBoxOk 4 ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_398 :
    b5bl_02_evBoxOk 4 ⟨1543, 1551, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_399 :
    b5bl_02_evBoxOk 4 ⟨1551, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_400 :
    b5bl_02_evBoxOk 4 ⟨1559, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_401 :
    b5bl_02_evBoxOk 4 ⟨1567, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_402 :
    b5bl_02_evBoxOk 4 ⟨1575, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_403 :
    b5bl_02_evBoxOk 4 ⟨1583, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_404 :
    b5bl_02_evBoxOk 4 ⟨1591, 1599, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_405 :
    b5bl_02_evBoxOk 4 ⟨1599, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_406 :
    b5bl_02_evBoxOk 4 ⟨1607, 1615, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_407 :
    b5bl_02_evBoxOk 4 ⟨1615, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_408 :
    b5bl_02_evBoxOk 4 ⟨1623, 1631, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_409 :
    b5bl_02_evBoxOk 4 ⟨1631, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_410 :
    b5bl_02_evBoxOk 4 ⟨1639, 1647, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_411 :
    b5bl_02_evBoxOk 4 ⟨1647, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_412 :
    b5bl_02_evBoxOk 4 ⟨1655, 1663, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_413 :
    b5bl_02_evBoxOk 4 ⟨1663, 1679, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_414 :
    b5bl_02_evBoxOk 4 ⟨1679, 1695, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_415 :
    b5bl_02_evBoxOk 4 ⟨1695, 1711, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_416 :
    b5bl_02_evBoxOk 4 ⟨1711, 1727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_417 :
    b5bl_02_evBoxOk 4 ⟨1727, 1743, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_418 :
    b5bl_02_evBoxOk 4 ⟨1743, 1759, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_419 :
    b5bl_02_evBoxOk 4 ⟨1759, 1775, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_420 :
    b5bl_02_evBoxOk 4 ⟨1775, 1791, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_421 :
    b5bl_02_evBoxOk 4 ⟨1791, 1807, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_422 :
    b5bl_02_evBoxOk 4 ⟨1807, 1823, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_423 :
    b5bl_02_evBoxOk 4 ⟨1823, 1839, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_424 :
    b5bl_02_evBoxOk 4 ⟨1839, 1855, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_425 :
    b5bl_02_evBoxOk 4 ⟨1855, 1871, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_426 :
    b5bl_02_evBoxOk 4 ⟨1871, 1887, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_427 :
    b5bl_02_evBoxOk 4 ⟨1887, 1903, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_428 :
    b5bl_02_evBoxOk 4 ⟨1903, 1919, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_429 :
    b5bl_02_evBoxOk 4 ⟨1919, 1935, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_430 :
    b5bl_02_evBoxOk 4 ⟨1935, 1951, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_431 :
    b5bl_02_evBoxOk 4 ⟨1951, 1967, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_432 :
    b5bl_02_evBoxOk 4 ⟨1967, 1983, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_433 :
    b5bl_02_evBoxOk 4 ⟨1983, 1999, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_434 :
    b5bl_02_evBoxOk 4 ⟨1999, 2015, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_435 :
    b5bl_02_evBoxOk 4 ⟨2015, 2047, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_436 :
    b5bl_02_evBoxOk 4 ⟨2047, 2079, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_437 :
    b5bl_02_evBoxOk 4 ⟨2079, 2111, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_438 :
    b5bl_02_evBoxOk 4 ⟨2111, 2143, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_439 :
    b5bl_02_evBoxOk 4 ⟨2143, 2175, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_440 :
    b5bl_02_evBoxOk 4 ⟨2175, 2207, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_441 :
    b5bl_02_evBoxOk 4 ⟨2207, 2239, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_442 :
    b5bl_02_evBoxOk 4 ⟨2239, 2271, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_443 :
    b5bl_02_evBoxOk 4 ⟨2271, 2303, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_444 :
    b5bl_02_evBoxOk 4 ⟨2303, 2335, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_445 :
    b5bl_02_evBoxOk 4 ⟨2335, 2367, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_446 :
    b5bl_02_evBoxOk 4 ⟨2367, 2399, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_447 :
    b5bl_02_evBoxOk 4 ⟨2399, 2431, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_448 :
    b5bl_02_evBoxOk 4 ⟨2431, 2463, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_449 :
    b5bl_02_evBoxOk 4 ⟨2463, 2495, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_450 :
    b5bl_02_evBoxOk 4 ⟨2495, 2527, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_451 :
    b5bl_02_evBoxOk 4 ⟨2527, 2559, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_452 :
    b5bl_02_evBoxOk 4 ⟨2559, 2591, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_453 :
    b5bl_02_evBoxOk 4 ⟨2591, 2623, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_454 :
    b5bl_02_evBoxOk 4 ⟨2623, 2655, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_455 :
    b5bl_02_evBoxOk 4 ⟨2655, 2687, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_456 :
    b5bl_02_evBoxOk 4 ⟨2687, 2719, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_457 :
    b5bl_02_evBoxOk 4 ⟨2719, 2751, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_458 :
    b5bl_02_evBoxOk 4 ⟨2751, 2815, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_459 :
    b5bl_02_evBoxOk 4 ⟨2815, 2879, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_460 :
    b5bl_02_evBoxOk 4 ⟨2879, 2943, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_461 :
    b5bl_02_evBoxOk 4 ⟨2943, 3007, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_462 :
    b5bl_02_evBoxOk 4 ⟨3007, 3071, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_463 :
    b5bl_02_evBoxOk 4 ⟨3071, 3135, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_464 :
    b5bl_02_evBoxOk 4 ⟨3135, 3199, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_465 :
    b5bl_02_evBoxOk 4 ⟨3199, 3263, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_466 :
    b5bl_02_evBoxOk 4 ⟨3263, 3327, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_467 :
    b5bl_02_evBoxOk 4 ⟨3327, 3391, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_468 :
    b5bl_02_evBoxOk 4 ⟨3391, 3455, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_469 :
    b5bl_02_evBoxOk 4 ⟨3455, 3519, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_470 :
    b5bl_02_evBoxOk 4 ⟨3519, 3583, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_471 :
    b5bl_02_evBoxOk 4 ⟨3583, 3647, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_472 :
    b5bl_02_evBoxOk 4 ⟨3647, 3711, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_473 :
    b5bl_02_evBoxOk 4 ⟨3711, 3775, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_474 :
    b5bl_02_evBoxOk 4 ⟨3775, 3839, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_475 :
    b5bl_02_evBoxOk 4 ⟨3839, 3903, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_476 :
    b5bl_02_evBoxOk 4 ⟨3903, 3967, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_477 :
    b5bl_02_evBoxOk 4 ⟨3967, 4031, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_478 :
    b5bl_02_evBoxOk 4 ⟨4031, 4095, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_479 :
    b5bl_02_evBoxOk 4 ⟨4095, 4159, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_480 :
    b5bl_02_evBoxOk 4 ⟨4159, 4223, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_481 :
    b5bl_02_evBoxOk 4 ⟨4223, 4351, 128, 8, 4, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_482 :
    b5bl_02_evBoxOk 4 ⟨4351, 4479, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_483 :
    b5bl_02_evBoxOk 4 ⟨4479, 4607, 128, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_484 :
    b5bl_02_evBoxOk 4 ⟨4607, 4735, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_485 :
    b5bl_02_evBoxOk 4 ⟨4735, 4863, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_486 :
    b5bl_02_evBoxOk 4 ⟨4863, 4991, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_487 :
    b5bl_02_evBoxOk 4 ⟨4991, 5119, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_488 :
    b5bl_02_evBoxOk 4 ⟨5119, 5247, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_489 :
    b5bl_02_evBoxOk 4 ⟨5247, 5375, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_490 :
    b5bl_02_evBoxOk 4 ⟨5375, 5503, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_491 :
    b5bl_02_evBoxOk 4 ⟨5503, 5631, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_492 :
    b5bl_02_evBoxOk 4 ⟨5631, 5759, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_493 :
    b5bl_02_evBoxOk 4 ⟨5759, 5887, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_494 :
    b5bl_02_evBoxOk 4 ⟨5887, 6015, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_495 :
    b5bl_02_evBoxOk 4 ⟨6015, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b5bl_02_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      783 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      5 1 (b5bl_02_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_59 <|
  hr
private theorem b5bl_02_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      923 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      783 128 (b5bl_02_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_119 <|
  hr
private theorem b5bl_02_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      998 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      923 128 (b5bl_02_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_179 <|
  hr
private theorem b5bl_02_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1103 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      998 128 (b5bl_02_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_239 <|
  hr
private theorem b5bl_02_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1253 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1103 128 (b5bl_02_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_299 <|
  hr
private theorem b5bl_02_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1373 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1253 128 (b5bl_02_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_359 <|
  hr
private theorem b5bl_02_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1775 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1373 128 (b5bl_02_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_419 <|
  hr
private theorem b5bl_02_ev4_ok_s7 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      4159 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      1775 128 (b5bl_02_ev4_boxes_c7 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_476 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_477 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_478 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_479 <|
  hr
private theorem b5bl_02_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      4159 128 b5bl_02_ev4_boxes_c8 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_480 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_481 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_482 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_483 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_484 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_485 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_486 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_487 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_488 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_489 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_490 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_491 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_492 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_493 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_494 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5bl_02_ev4_495 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5bl_02_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_02_m11 b5bl_02_m12 b5bl_02_m22
      b5bl_02_m11Col b5bl_02_m12Col b5bl_02_m22Col
      b5bl_02_hsI b5bl_02_hσI b5bl_02_heI
      4 48 1
      5 1 b5bl_02_ev4_boxes = true :=
  b5bl_02_ev4_ok_s0 <|
  b5bl_02_ev4_ok_s1 <|
  b5bl_02_ev4_ok_s2 <|
  b5bl_02_ev4_ok_s3 <|
  b5bl_02_ev4_ok_s4 <|
  b5bl_02_ev4_ok_s5 <|
  b5bl_02_ev4_ok_s6 <|
  b5bl_02_ev4_ok_s7 <|
  b5bl_02_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
