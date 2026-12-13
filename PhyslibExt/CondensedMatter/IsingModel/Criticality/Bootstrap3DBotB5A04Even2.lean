/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5A04Core

/-!
# Mixed Even Chunk 2 for `[0.517,0.5177]x[1.380667,1.382083]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b5a_04` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5a_04_ev4_0 :
    b5a_04_evBoxOk 4 ⟨320, 321, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_1 :
    b5a_04_evBoxOk 4 ⟨321, 323, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_2 :
    b5a_04_evBoxOk 4 ⟨323, 325, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_3 :
    b5a_04_evBoxOk 4 ⟨325, 327, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_4 :
    b5a_04_evBoxOk 4 ⟨327, 329, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_5 :
    b5a_04_evBoxOk 4 ⟨329, 331, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_6 :
    b5a_04_evBoxOk 4 ⟨331, 332, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_7 :
    b5a_04_evBoxOk 4 ⟨332, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_8 :
    b5a_04_evBoxOk 4 ⟨333, 334, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_9 :
    b5a_04_evBoxOk 4 ⟨334, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_10 :
    b5a_04_evBoxOk 4 ⟨335, 336, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_11 :
    b5a_04_evBoxOk 4 ⟨336, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_12 :
    b5a_04_evBoxOk 4 ⟨337, 338, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_13 :
    b5a_04_evBoxOk 4 ⟨676, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_14 :
    b5a_04_evBoxOk 4 ⟨677, 678, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_15 :
    b5a_04_evBoxOk 4 ⟨678, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_16 :
    b5a_04_evBoxOk 4 ⟨679, 680, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_17 :
    b5a_04_evBoxOk 4 ⟨680, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_18 :
    b5a_04_evBoxOk 4 ⟨681, 682, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_19 :
    b5a_04_evBoxOk 4 ⟨682, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_20 :
    b5a_04_evBoxOk 4 ⟨683, 684, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_21 :
    b5a_04_evBoxOk 4 ⟨684, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_22 :
    b5a_04_evBoxOk 4 ⟨685, 686, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_23 :
    b5a_04_evBoxOk 4 ⟨686, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_24 :
    b5a_04_evBoxOk 4 ⟨687, 688, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_25 :
    b5a_04_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_26 :
    b5a_04_evBoxOk 4 ⟨689, 691, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_27 :
    b5a_04_evBoxOk 4 ⟨691, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_28 :
    b5a_04_evBoxOk 4 ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_29 :
    b5a_04_evBoxOk 4 ⟨695, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_30 :
    b5a_04_evBoxOk 4 ⟨697, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_31 :
    b5a_04_evBoxOk 4 ⟨699, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_32 :
    b5a_04_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_33 :
    b5a_04_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_34 :
    b5a_04_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_35 :
    b5a_04_evBoxOk 4 ⟨707, 709, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_36 :
    b5a_04_evBoxOk 4 ⟨709, 711, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_37 :
    b5a_04_evBoxOk 4 ⟨711, 715, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_38 :
    b5a_04_evBoxOk 4 ⟨715, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_39 :
    b5a_04_evBoxOk 4 ⟨719, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_40 :
    b5a_04_evBoxOk 4 ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_41 :
    b5a_04_evBoxOk 4 ⟨727, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_42 :
    b5a_04_evBoxOk 4 ⟨731, 735, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_43 :
    b5a_04_evBoxOk 4 ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_44 :
    b5a_04_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_45 :
    b5a_04_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_46 :
    b5a_04_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_47 :
    b5a_04_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_48 :
    b5a_04_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_49 :
    b5a_04_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_50 :
    b5a_04_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_51 :
    b5a_04_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_52 :
    b5a_04_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_53 :
    b5a_04_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_54 :
    b5a_04_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_55 :
    b5a_04_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_56 :
    b5a_04_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_57 :
    b5a_04_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_58 :
    b5a_04_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_59 :
    b5a_04_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_60 :
    b5a_04_evBoxOk 4 ⟨803, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_61 :
    b5a_04_evBoxOk 4 ⟨807, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_62 :
    b5a_04_evBoxOk 4 ⟨811, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_63 :
    b5a_04_evBoxOk 4 ⟨815, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_64 :
    b5a_04_evBoxOk 4 ⟨819, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_65 :
    b5a_04_evBoxOk 4 ⟨823, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_66 :
    b5a_04_evBoxOk 4 ⟨827, 831, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_67 :
    b5a_04_evBoxOk 4 ⟨831, 835, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_68 :
    b5a_04_evBoxOk 4 ⟨835, 837, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_69 :
    b5a_04_evBoxOk 4 ⟨837, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_70 :
    b5a_04_evBoxOk 4 ⟨839, 841, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_71 :
    b5a_04_evBoxOk 4 ⟨841, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_72 :
    b5a_04_evBoxOk 4 ⟨843, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_73 :
    b5a_04_evBoxOk 4 ⟨845, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_74 :
    b5a_04_evBoxOk 4 ⟨847, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_75 :
    b5a_04_evBoxOk 4 ⟨849, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_76 :
    b5a_04_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_77 :
    b5a_04_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_78 :
    b5a_04_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_79 :
    b5a_04_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_80 :
    b5a_04_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_81 :
    b5a_04_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_82 :
    b5a_04_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_83 :
    b5a_04_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_84 :
    b5a_04_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_85 :
    b5a_04_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_86 :
    b5a_04_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_87 :
    b5a_04_evBoxOk 4 ⟨873, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_88 :
    b5a_04_evBoxOk 4 ⟨875, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_89 :
    b5a_04_evBoxOk 4 ⟨877, 879, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_90 :
    b5a_04_evBoxOk 4 ⟨879, 881, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_91 :
    b5a_04_evBoxOk 4 ⟨881, 883, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_92 :
    b5a_04_evBoxOk 4 ⟨883, 885, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_93 :
    b5a_04_evBoxOk 4 ⟨885, 887, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_94 :
    b5a_04_evBoxOk 4 ⟨887, 889, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_95 :
    b5a_04_evBoxOk 4 ⟨889, 891, 128, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_96 :
    b5a_04_evBoxOk 4 ⟨891, 892, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_97 :
    b5a_04_evBoxOk 4 ⟨892, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_98 :
    b5a_04_evBoxOk 4 ⟨893, 894, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_99 :
    b5a_04_evBoxOk 4 ⟨894, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_100 :
    b5a_04_evBoxOk 4 ⟨895, 896, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_101 :
    b5a_04_evBoxOk 4 ⟨896, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_102 :
    b5a_04_evBoxOk 4 ⟨897, 898, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_103 :
    b5a_04_evBoxOk 4 ⟨898, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_104 :
    b5a_04_evBoxOk 4 ⟨899, 900, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_105 :
    b5a_04_evBoxOk 4 ⟨900, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_106 :
    b5a_04_evBoxOk 4 ⟨901, 902, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_107 :
    b5a_04_evBoxOk 4 ⟨902, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_108 :
    b5a_04_evBoxOk 4 ⟨903, 904, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_109 :
    b5a_04_evBoxOk 4 ⟨904, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_110 :
    b5a_04_evBoxOk 4 ⟨905, 906, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_111 :
    b5a_04_evBoxOk 4 ⟨906, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_112 :
    b5a_04_evBoxOk 4 ⟨907, 908, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_113 :
    b5a_04_evBoxOk 4 ⟨908, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_114 :
    b5a_04_evBoxOk 4 ⟨909, 910, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_115 :
    b5a_04_evBoxOk 4 ⟨910, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_116 :
    b5a_04_evBoxOk 4 ⟨911, 912, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_117 :
    b5a_04_evBoxOk 4 ⟨912, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_118 :
    b5a_04_evBoxOk 4 ⟨913, 914, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_119 :
    b5a_04_evBoxOk 4 ⟨914, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_120 :
    b5a_04_evBoxOk 4 ⟨915, 916, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_121 :
    b5a_04_evBoxOk 4 ⟨916, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_122 :
    b5a_04_evBoxOk 4 ⟨917, 918, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_123 :
    b5a_04_evBoxOk 4 ⟨918, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_124 :
    b5a_04_evBoxOk 4 ⟨919, 920, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_125 :
    b5a_04_evBoxOk 4 ⟨920, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_126 :
    b5a_04_evBoxOk 4 ⟨921, 922, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_127 :
    b5a_04_evBoxOk 4 ⟨922, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_128 :
    b5a_04_evBoxOk 4 ⟨923, 924, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_129 :
    b5a_04_evBoxOk 4 ⟨924, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_130 :
    b5a_04_evBoxOk 4 ⟨925, 926, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_131 :
    b5a_04_evBoxOk 4 ⟨926, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_132 :
    b5a_04_evBoxOk 4 ⟨927, 928, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_133 :
    b5a_04_evBoxOk 4 ⟨464, 465, 64, 21, 9, 2⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_134 :
    b5a_04_evBoxOk 4 ⟨465, 466, 64, 21, 8, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_135 :
    b5a_04_evBoxOk 4 ⟨466, 467, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_136 :
    b5a_04_evBoxOk 4 ⟨467, 468, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_137 :
    b5a_04_evBoxOk 4 ⟨468, 469, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_138 :
    b5a_04_evBoxOk 4 ⟨469, 470, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_139 :
    b5a_04_evBoxOk 4 ⟨470, 471, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_140 :
    b5a_04_evBoxOk 4 ⟨471, 472, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_141 :
    b5a_04_evBoxOk 4 ⟨472, 473, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_142 :
    b5a_04_evBoxOk 4 ⟨473, 474, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_143 :
    b5a_04_evBoxOk 4 ⟨474, 475, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_144 :
    b5a_04_evBoxOk 4 ⟨475, 476, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_145 :
    b5a_04_evBoxOk 4 ⟨476, 477, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_146 :
    b5a_04_evBoxOk 4 ⟨477, 478, 64, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_147 :
    b5a_04_evBoxOk 4 ⟨478, 479, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_148 :
    b5a_04_evBoxOk 4 ⟨479, 480, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_149 :
    b5a_04_evBoxOk 4 ⟨480, 481, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_150 :
    b5a_04_evBoxOk 4 ⟨481, 482, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_151 :
    b5a_04_evBoxOk 4 ⟨482, 483, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_152 :
    b5a_04_evBoxOk 4 ⟨483, 484, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_153 :
    b5a_04_evBoxOk 4 ⟨484, 485, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_154 :
    b5a_04_evBoxOk 4 ⟨485, 486, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_155 :
    b5a_04_evBoxOk 4 ⟨486, 487, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_156 :
    b5a_04_evBoxOk 4 ⟨487, 488, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_157 :
    b5a_04_evBoxOk 4 ⟨488, 489, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_158 :
    b5a_04_evBoxOk 4 ⟨489, 490, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_159 :
    b5a_04_evBoxOk 4 ⟨490, 491, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_160 :
    b5a_04_evBoxOk 4 ⟨491, 492, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_161 :
    b5a_04_evBoxOk 4 ⟨492, 493, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_162 :
    b5a_04_evBoxOk 4 ⟨493, 494, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_163 :
    b5a_04_evBoxOk 4 ⟨494, 495, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_164 :
    b5a_04_evBoxOk 4 ⟨495, 496, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_165 :
    b5a_04_evBoxOk 4 ⟨496, 497, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_166 :
    b5a_04_evBoxOk 4 ⟨497, 498, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_167 :
    b5a_04_evBoxOk 4 ⟨498, 499, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_168 :
    b5a_04_evBoxOk 4 ⟨499, 500, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_169 :
    b5a_04_evBoxOk 4 ⟨500, 501, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_170 :
    b5a_04_evBoxOk 4 ⟨501, 502, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_171 :
    b5a_04_evBoxOk 4 ⟨502, 503, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_172 :
    b5a_04_evBoxOk 4 ⟨503, 504, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_173 :
    b5a_04_evBoxOk 4 ⟨504, 505, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_174 :
    b5a_04_evBoxOk 4 ⟨505, 506, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_175 :
    b5a_04_evBoxOk 4 ⟨506, 507, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_176 :
    b5a_04_evBoxOk 4 ⟨507, 508, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_177 :
    b5a_04_evBoxOk 4 ⟨508, 509, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_178 :
    b5a_04_evBoxOk 4 ⟨509, 510, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_179 :
    b5a_04_evBoxOk 4 ⟨510, 511, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_180 :
    b5a_04_evBoxOk 4 ⟨511, 512, 64, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_181 :
    b5a_04_evBoxOk 4 ⟨512, 513, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_182 :
    b5a_04_evBoxOk 4 ⟨513, 514, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_183 :
    b5a_04_evBoxOk 4 ⟨514, 515, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_184 :
    b5a_04_evBoxOk 4 ⟨515, 516, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_185 :
    b5a_04_evBoxOk 4 ⟨516, 517, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_186 :
    b5a_04_evBoxOk 4 ⟨517, 518, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_187 :
    b5a_04_evBoxOk 4 ⟨518, 519, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_188 :
    b5a_04_evBoxOk 4 ⟨519, 520, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_189 :
    b5a_04_evBoxOk 4 ⟨520, 521, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_190 :
    b5a_04_evBoxOk 4 ⟨521, 522, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_191 :
    b5a_04_evBoxOk 4 ⟨522, 523, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_192 :
    b5a_04_evBoxOk 4 ⟨523, 524, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_193 :
    b5a_04_evBoxOk 4 ⟨524, 525, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_194 :
    b5a_04_evBoxOk 4 ⟨525, 526, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_195 :
    b5a_04_evBoxOk 4 ⟨526, 527, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_196 :
    b5a_04_evBoxOk 4 ⟨527, 528, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_197 :
    b5a_04_evBoxOk 4 ⟨528, 529, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_198 :
    b5a_04_evBoxOk 4 ⟨529, 530, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_199 :
    b5a_04_evBoxOk 4 ⟨530, 531, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_200 :
    b5a_04_evBoxOk 4 ⟨531, 532, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_201 :
    b5a_04_evBoxOk 4 ⟨532, 533, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_202 :
    b5a_04_evBoxOk 4 ⟨533, 534, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_203 :
    b5a_04_evBoxOk 4 ⟨534, 535, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_204 :
    b5a_04_evBoxOk 4 ⟨535, 536, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_205 :
    b5a_04_evBoxOk 4 ⟨536, 537, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_206 :
    b5a_04_evBoxOk 4 ⟨537, 538, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_207 :
    b5a_04_evBoxOk 4 ⟨538, 539, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_208 :
    b5a_04_evBoxOk 4 ⟨539, 540, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_209 :
    b5a_04_evBoxOk 4 ⟨540, 541, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_210 :
    b5a_04_evBoxOk 4 ⟨541, 542, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_211 :
    b5a_04_evBoxOk 4 ⟨542, 543, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_212 :
    b5a_04_evBoxOk 4 ⟨543, 544, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_213 :
    b5a_04_evBoxOk 4 ⟨544, 545, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_214 :
    b5a_04_evBoxOk 4 ⟨545, 546, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_215 :
    b5a_04_evBoxOk 4 ⟨546, 547, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_216 :
    b5a_04_evBoxOk 4 ⟨547, 548, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_217 :
    b5a_04_evBoxOk 4 ⟨548, 549, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_218 :
    b5a_04_evBoxOk 4 ⟨549, 550, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_219 :
    b5a_04_evBoxOk 4 ⟨550, 551, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_220 :
    b5a_04_evBoxOk 4 ⟨551, 552, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_221 :
    b5a_04_evBoxOk 4 ⟨552, 553, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_222 :
    b5a_04_evBoxOk 4 ⟨553, 554, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_223 :
    b5a_04_evBoxOk 4 ⟨554, 555, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_224 :
    b5a_04_evBoxOk 4 ⟨555, 556, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_225 :
    b5a_04_evBoxOk 4 ⟨556, 557, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_226 :
    b5a_04_evBoxOk 4 ⟨557, 558, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_227 :
    b5a_04_evBoxOk 4 ⟨558, 559, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_228 :
    b5a_04_evBoxOk 4 ⟨559, 560, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_229 :
    b5a_04_evBoxOk 4 ⟨560, 561, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_230 :
    b5a_04_evBoxOk 4 ⟨561, 562, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_231 :
    b5a_04_evBoxOk 4 ⟨562, 563, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_232 :
    b5a_04_evBoxOk 4 ⟨563, 564, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_233 :
    b5a_04_evBoxOk 4 ⟨564, 565, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_234 :
    b5a_04_evBoxOk 4 ⟨565, 566, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_235 :
    b5a_04_evBoxOk 4 ⟨566, 567, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_236 :
    b5a_04_evBoxOk 4 ⟨567, 568, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_237 :
    b5a_04_evBoxOk 4 ⟨568, 569, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_238 :
    b5a_04_evBoxOk 4 ⟨569, 570, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_239 :
    b5a_04_evBoxOk 4 ⟨570, 571, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_240 :
    b5a_04_evBoxOk 4 ⟨571, 572, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_241 :
    b5a_04_evBoxOk 4 ⟨572, 573, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_242 :
    b5a_04_evBoxOk 4 ⟨573, 574, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_243 :
    b5a_04_evBoxOk 4 ⟨574, 575, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_244 :
    b5a_04_evBoxOk 4 ⟨575, 576, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_245 :
    b5a_04_evBoxOk 4 ⟨576, 577, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_246 :
    b5a_04_evBoxOk 4 ⟨577, 578, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_247 :
    b5a_04_evBoxOk 4 ⟨578, 579, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_248 :
    b5a_04_evBoxOk 4 ⟨579, 580, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_249 :
    b5a_04_evBoxOk 4 ⟨580, 581, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_250 :
    b5a_04_evBoxOk 4 ⟨581, 582, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_251 :
    b5a_04_evBoxOk 4 ⟨582, 583, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_252 :
    b5a_04_evBoxOk 4 ⟨583, 584, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_253 :
    b5a_04_evBoxOk 4 ⟨584, 585, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_254 :
    b5a_04_evBoxOk 4 ⟨585, 586, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_255 :
    b5a_04_evBoxOk 4 ⟨586, 587, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_256 :
    b5a_04_evBoxOk 4 ⟨587, 588, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_257 :
    b5a_04_evBoxOk 4 ⟨588, 589, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_258 :
    b5a_04_evBoxOk 4 ⟨589, 590, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_259 :
    b5a_04_evBoxOk 4 ⟨590, 591, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_260 :
    b5a_04_evBoxOk 4 ⟨591, 592, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_261 :
    b5a_04_evBoxOk 4 ⟨592, 593, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_262 :
    b5a_04_evBoxOk 4 ⟨593, 594, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_263 :
    b5a_04_evBoxOk 4 ⟨594, 595, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_264 :
    b5a_04_evBoxOk 4 ⟨595, 596, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_265 :
    b5a_04_evBoxOk 4 ⟨596, 597, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_266 :
    b5a_04_evBoxOk 4 ⟨597, 598, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_267 :
    b5a_04_evBoxOk 4 ⟨598, 599, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_268 :
    b5a_04_evBoxOk 4 ⟨599, 600, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_269 :
    b5a_04_evBoxOk 4 ⟨600, 601, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_270 :
    b5a_04_evBoxOk 4 ⟨601, 602, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_271 :
    b5a_04_evBoxOk 4 ⟨602, 603, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_272 :
    b5a_04_evBoxOk 4 ⟨603, 604, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_273 :
    b5a_04_evBoxOk 4 ⟨604, 605, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_274 :
    b5a_04_evBoxOk 4 ⟨605, 606, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_275 :
    b5a_04_evBoxOk 4 ⟨606, 607, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_276 :
    b5a_04_evBoxOk 4 ⟨607, 608, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_277 :
    b5a_04_evBoxOk 4 ⟨608, 609, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_278 :
    b5a_04_evBoxOk 4 ⟨609, 610, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_279 :
    b5a_04_evBoxOk 4 ⟨610, 611, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_280 :
    b5a_04_evBoxOk 4 ⟨611, 612, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_281 :
    b5a_04_evBoxOk 4 ⟨612, 613, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_282 :
    b5a_04_evBoxOk 4 ⟨613, 614, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_283 :
    b5a_04_evBoxOk 4 ⟨614, 615, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_284 :
    b5a_04_evBoxOk 4 ⟨615, 616, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_285 :
    b5a_04_evBoxOk 4 ⟨616, 617, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_286 :
    b5a_04_evBoxOk 4 ⟨617, 618, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_287 :
    b5a_04_evBoxOk 4 ⟨618, 619, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_288 :
    b5a_04_evBoxOk 4 ⟨619, 620, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_289 :
    b5a_04_evBoxOk 4 ⟨620, 621, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_290 :
    b5a_04_evBoxOk 4 ⟨621, 622, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_291 :
    b5a_04_evBoxOk 4 ⟨622, 623, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_292 :
    b5a_04_evBoxOk 4 ⟨623, 624, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_293 :
    b5a_04_evBoxOk 4 ⟨624, 625, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_294 :
    b5a_04_evBoxOk 4 ⟨625, 626, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_295 :
    b5a_04_evBoxOk 4 ⟨626, 627, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_296 :
    b5a_04_evBoxOk 4 ⟨627, 628, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_297 :
    b5a_04_evBoxOk 4 ⟨628, 629, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_298 :
    b5a_04_evBoxOk 4 ⟨629, 630, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_299 :
    b5a_04_evBoxOk 4 ⟨630, 631, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_300 :
    b5a_04_evBoxOk 4 ⟨631, 632, 64, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_301 :
    b5a_04_evBoxOk 4 ⟨632, 633, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_302 :
    b5a_04_evBoxOk 4 ⟨633, 634, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_303 :
    b5a_04_evBoxOk 4 ⟨634, 635, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_304 :
    b5a_04_evBoxOk 4 ⟨635, 636, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_305 :
    b5a_04_evBoxOk 4 ⟨636, 637, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_306 :
    b5a_04_evBoxOk 4 ⟨637, 638, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_307 :
    b5a_04_evBoxOk 4 ⟨638, 639, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_308 :
    b5a_04_evBoxOk 4 ⟨639, 640, 64, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_309 :
    b5a_04_evBoxOk 4 ⟨640, 641, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_310 :
    b5a_04_evBoxOk 4 ⟨641, 642, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_311 :
    b5a_04_evBoxOk 4 ⟨642, 643, 64, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_312 :
    b5a_04_evBoxOk 4 ⟨643, 644, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_313 :
    b5a_04_evBoxOk 4 ⟨644, 645, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_314 :
    b5a_04_evBoxOk 4 ⟨645, 646, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_315 :
    b5a_04_evBoxOk 4 ⟨646, 647, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_316 :
    b5a_04_evBoxOk 4 ⟨647, 648, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_317 :
    b5a_04_evBoxOk 4 ⟨648, 649, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_318 :
    b5a_04_evBoxOk 4 ⟨649, 650, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_319 :
    b5a_04_evBoxOk 4 ⟨650, 651, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_320 :
    b5a_04_evBoxOk 4 ⟨651, 652, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_321 :
    b5a_04_evBoxOk 4 ⟨652, 653, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_322 :
    b5a_04_evBoxOk 4 ⟨653, 654, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_323 :
    b5a_04_evBoxOk 4 ⟨654, 655, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_324 :
    b5a_04_evBoxOk 4 ⟨655, 656, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_325 :
    b5a_04_evBoxOk 4 ⟨656, 657, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_326 :
    b5a_04_evBoxOk 4 ⟨657, 658, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_327 :
    b5a_04_evBoxOk 4 ⟨658, 659, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_328 :
    b5a_04_evBoxOk 4 ⟨659, 660, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_329 :
    b5a_04_evBoxOk 4 ⟨660, 661, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_330 :
    b5a_04_evBoxOk 4 ⟨661, 662, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_331 :
    b5a_04_evBoxOk 4 ⟨662, 663, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_332 :
    b5a_04_evBoxOk 4 ⟨663, 664, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_333 :
    b5a_04_evBoxOk 4 ⟨664, 665, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_334 :
    b5a_04_evBoxOk 4 ⟨665, 666, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_335 :
    b5a_04_evBoxOk 4 ⟨666, 667, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_336 :
    b5a_04_evBoxOk 4 ⟨667, 668, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_337 :
    b5a_04_evBoxOk 4 ⟨668, 669, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_338 :
    b5a_04_evBoxOk 4 ⟨669, 670, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_339 :
    b5a_04_evBoxOk 4 ⟨670, 671, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_340 :
    b5a_04_evBoxOk 4 ⟨671, 672, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_341 :
    b5a_04_evBoxOk 4 ⟨672, 673, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_342 :
    b5a_04_evBoxOk 4 ⟨673, 674, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_343 :
    b5a_04_evBoxOk 4 ⟨674, 675, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_344 :
    b5a_04_evBoxOk 4 ⟨675, 676, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_345 :
    b5a_04_evBoxOk 4 ⟨676, 677, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_346 :
    b5a_04_evBoxOk 4 ⟨677, 678, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_347 :
    b5a_04_evBoxOk 4 ⟨678, 679, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_348 :
    b5a_04_evBoxOk 4 ⟨679, 681, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_349 :
    b5a_04_evBoxOk 4 ⟨681, 683, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_350 :
    b5a_04_evBoxOk 4 ⟨683, 685, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_351 :
    b5a_04_evBoxOk 4 ⟨685, 687, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_352 :
    b5a_04_evBoxOk 4 ⟨687, 689, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_353 :
    b5a_04_evBoxOk 4 ⟨689, 691, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_354 :
    b5a_04_evBoxOk 4 ⟨691, 693, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_355 :
    b5a_04_evBoxOk 4 ⟨693, 695, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_356 :
    b5a_04_evBoxOk 4 ⟨695, 697, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_357 :
    b5a_04_evBoxOk 4 ⟨697, 699, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_358 :
    b5a_04_evBoxOk 4 ⟨699, 701, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_359 :
    b5a_04_evBoxOk 4 ⟨701, 703, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_360 :
    b5a_04_evBoxOk 4 ⟨703, 705, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_361 :
    b5a_04_evBoxOk 4 ⟨705, 707, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_362 :
    b5a_04_evBoxOk 4 ⟨707, 709, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_363 :
    b5a_04_evBoxOk 4 ⟨709, 711, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_364 :
    b5a_04_evBoxOk 4 ⟨711, 713, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_365 :
    b5a_04_evBoxOk 4 ⟨713, 715, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_366 :
    b5a_04_evBoxOk 4 ⟨715, 717, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_367 :
    b5a_04_evBoxOk 4 ⟨717, 719, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_368 :
    b5a_04_evBoxOk 4 ⟨719, 721, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_369 :
    b5a_04_evBoxOk 4 ⟨721, 723, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_370 :
    b5a_04_evBoxOk 4 ⟨723, 725, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_371 :
    b5a_04_evBoxOk 4 ⟨725, 727, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_372 :
    b5a_04_evBoxOk 4 ⟨727, 729, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_373 :
    b5a_04_evBoxOk 4 ⟨729, 733, 64, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_374 :
    b5a_04_evBoxOk 4 ⟨733, 737, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_375 :
    b5a_04_evBoxOk 4 ⟨737, 741, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_376 :
    b5a_04_evBoxOk 4 ⟨741, 745, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_377 :
    b5a_04_evBoxOk 4 ⟨745, 749, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_378 :
    b5a_04_evBoxOk 4 ⟨749, 753, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_379 :
    b5a_04_evBoxOk 4 ⟨753, 757, 64, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_380 :
    b5a_04_evBoxOk 4 ⟨757, 761, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_381 :
    b5a_04_evBoxOk 4 ⟨761, 765, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_382 :
    b5a_04_evBoxOk 4 ⟨765, 769, 64, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_383 :
    b5a_04_evBoxOk 4 ⟨769, 773, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_384 :
    b5a_04_evBoxOk 4 ⟨773, 777, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_385 :
    b5a_04_evBoxOk 4 ⟨777, 781, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_386 :
    b5a_04_evBoxOk 4 ⟨781, 785, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_387 :
    b5a_04_evBoxOk 4 ⟨785, 789, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_388 :
    b5a_04_evBoxOk 4 ⟨789, 793, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_389 :
    b5a_04_evBoxOk 4 ⟨793, 797, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_390 :
    b5a_04_evBoxOk 4 ⟨797, 801, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_391 :
    b5a_04_evBoxOk 4 ⟨801, 805, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_392 :
    b5a_04_evBoxOk 4 ⟨805, 809, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_393 :
    b5a_04_evBoxOk 4 ⟨809, 813, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_394 :
    b5a_04_evBoxOk 4 ⟨813, 817, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_395 :
    b5a_04_evBoxOk 4 ⟨817, 821, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_396 :
    b5a_04_evBoxOk 4 ⟨821, 825, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_397 :
    b5a_04_evBoxOk 4 ⟨825, 833, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_398 :
    b5a_04_evBoxOk 4 ⟨833, 841, 64, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_399 :
    b5a_04_evBoxOk 4 ⟨841, 849, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_400 :
    b5a_04_evBoxOk 4 ⟨849, 857, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_401 :
    b5a_04_evBoxOk 4 ⟨857, 865, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_402 :
    b5a_04_evBoxOk 4 ⟨865, 873, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_403 :
    b5a_04_evBoxOk 4 ⟨873, 881, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_404 :
    b5a_04_evBoxOk 4 ⟨881, 889, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_405 :
    b5a_04_evBoxOk 4 ⟨889, 897, 64, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_406 :
    b5a_04_evBoxOk 4 ⟨897, 905, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_407 :
    b5a_04_evBoxOk 4 ⟨905, 913, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_408 :
    b5a_04_evBoxOk 4 ⟨913, 921, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_409 :
    b5a_04_evBoxOk 4 ⟨921, 929, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_410 :
    b5a_04_evBoxOk 4 ⟨929, 937, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_411 :
    b5a_04_evBoxOk 4 ⟨937, 945, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_412 :
    b5a_04_evBoxOk 4 ⟨945, 953, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_413 :
    b5a_04_evBoxOk 4 ⟨953, 961, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_414 :
    b5a_04_evBoxOk 4 ⟨961, 969, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_415 :
    b5a_04_evBoxOk 4 ⟨969, 977, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_416 :
    b5a_04_evBoxOk 4 ⟨977, 985, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_417 :
    b5a_04_evBoxOk 4 ⟨985, 993, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_418 :
    b5a_04_evBoxOk 4 ⟨993, 1001, 64, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_419 :
    b5a_04_evBoxOk 4 ⟨1001, 1017, 64, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_420 :
    b5a_04_evBoxOk 4 ⟨1017, 1033, 64, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_421 :
    b5a_04_evBoxOk 4 ⟨1033, 1049, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_422 :
    b5a_04_evBoxOk 4 ⟨1049, 1065, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_423 :
    b5a_04_evBoxOk 4 ⟨1065, 1081, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_424 :
    b5a_04_evBoxOk 4 ⟨1081, 1097, 64, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_425 :
    b5a_04_evBoxOk 4 ⟨1097, 1113, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_426 :
    b5a_04_evBoxOk 4 ⟨1113, 1129, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_427 :
    b5a_04_evBoxOk 4 ⟨1129, 1145, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_428 :
    b5a_04_evBoxOk 4 ⟨1145, 1161, 64, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_429 :
    b5a_04_evBoxOk 4 ⟨1161, 1177, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_430 :
    b5a_04_evBoxOk 4 ⟨1177, 1193, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_431 :
    b5a_04_evBoxOk 4 ⟨1193, 1209, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_432 :
    b5a_04_evBoxOk 4 ⟨1209, 1225, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_433 :
    b5a_04_evBoxOk 4 ⟨1225, 1241, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_434 :
    b5a_04_evBoxOk 4 ⟨1241, 1257, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_435 :
    b5a_04_evBoxOk 4 ⟨1257, 1273, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_436 :
    b5a_04_evBoxOk 4 ⟨1273, 1289, 64, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_437 :
    b5a_04_evBoxOk 4 ⟨1289, 1305, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_438 :
    b5a_04_evBoxOk 4 ⟨1305, 1321, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_439 :
    b5a_04_evBoxOk 4 ⟨1321, 1337, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_440 :
    b5a_04_evBoxOk 4 ⟨1337, 1369, 64, 14, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_441 :
    b5a_04_evBoxOk 4 ⟨1369, 1401, 64, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_442 :
    b5a_04_evBoxOk 4 ⟨1401, 1433, 64, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_443 :
    b5a_04_evBoxOk 4 ⟨1433, 1465, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_444 :
    b5a_04_evBoxOk 4 ⟨1465, 1497, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_445 :
    b5a_04_evBoxOk 4 ⟨1497, 1529, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_446 :
    b5a_04_evBoxOk 4 ⟨1529, 1561, 64, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_447 :
    b5a_04_evBoxOk 4 ⟨1561, 1593, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_448 :
    b5a_04_evBoxOk 4 ⟨1593, 1625, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_449 :
    b5a_04_evBoxOk 4 ⟨1625, 1657, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_450 :
    b5a_04_evBoxOk 4 ⟨1657, 1689, 64, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_451 :
    b5a_04_evBoxOk 4 ⟨1689, 1721, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_452 :
    b5a_04_evBoxOk 4 ⟨1721, 1753, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_453 :
    b5a_04_evBoxOk 4 ⟨1753, 1785, 64, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_454 :
    b5a_04_evBoxOk 4 ⟨1785, 1817, 64, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_455 :
    b5a_04_evBoxOk 4 ⟨1817, 1849, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_456 :
    b5a_04_evBoxOk 4 ⟨1849, 1881, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_457 :
    b5a_04_evBoxOk 4 ⟨1881, 1913, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_458 :
    b5a_04_evBoxOk 4 ⟨1913, 1945, 64, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_459 :
    b5a_04_evBoxOk 4 ⟨1945, 1977, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_460 :
    b5a_04_evBoxOk 4 ⟨1977, 2009, 64, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_461 :
    b5a_04_evBoxOk 4 ⟨2009, 2073, 64, 9, 5, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_462 :
    b5a_04_evBoxOk 4 ⟨2073, 2137, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_463 :
    b5a_04_evBoxOk 4 ⟨2137, 2201, 64, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_464 :
    b5a_04_evBoxOk 4 ⟨2201, 2265, 64, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_465 :
    b5a_04_evBoxOk 4 ⟨2265, 2329, 64, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_466 :
    b5a_04_evBoxOk 4 ⟨2329, 2393, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_467 :
    b5a_04_evBoxOk 4 ⟨2393, 2457, 64, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_468 :
    b5a_04_evBoxOk 4 ⟨2457, 2521, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_469 :
    b5a_04_evBoxOk 4 ⟨2521, 2585, 64, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_470 :
    b5a_04_evBoxOk 4 ⟨2585, 2649, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_471 :
    b5a_04_evBoxOk 4 ⟨2649, 2713, 64, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_472 :
    b5a_04_evBoxOk 4 ⟨2713, 2777, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_473 :
    b5a_04_evBoxOk 4 ⟨2777, 2841, 64, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_474 :
    b5a_04_evBoxOk 4 ⟨2841, 2905, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_475 :
    b5a_04_evBoxOk 4 ⟨2905, 2969, 64, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_476 :
    b5a_04_evBoxOk 4 ⟨2969, 3072, 64, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem b5a_04_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      803 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      5 1 (b5a_04_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_59 <|
  hr
private theorem b5a_04_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      915 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      803 128 (b5a_04_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_119 <|
  hr
private theorem b5a_04_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      511 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      915 128 (b5a_04_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_179 <|
  hr
private theorem b5a_04_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      571 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      511 64 (b5a_04_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_239 <|
  hr
private theorem b5a_04_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      631 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      571 64 (b5a_04_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_299 <|
  hr
private theorem b5a_04_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      703 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      631 64 (b5a_04_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_359 <|
  hr
private theorem b5a_04_ev4_ok_s6 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      1017 64 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      703 64 (b5a_04_ev4_boxes_c6 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_380 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_381 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_382 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_383 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_384 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_385 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_386 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_387 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_388 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_389 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_390 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_391 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_392 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_393 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_394 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_395 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_396 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_397 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_398 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_399 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_400 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_401 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_402 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_403 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_404 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_405 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_406 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_407 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_408 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_409 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_410 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_411 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_412 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_413 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_414 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_415 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_416 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_417 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_418 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_419 <|
  hr
private theorem b5a_04_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      1017 64 b5a_04_ev4_boxes_c7 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_420 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_421 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_422 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_423 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_424 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_425 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_426 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_427 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_428 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_429 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_430 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_431 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_432 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_433 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_434 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_435 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_436 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_437 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_438 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_439 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_440 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_441 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_442 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_443 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_444 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_445 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_446 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_447 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_448 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_449 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_450 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_451 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_452 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_453 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_454 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_455 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_456 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_457 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_458 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_459 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_460 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_461 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_462 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_463 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_464 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_465 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_466 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_467 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_468 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_469 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_470 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_471 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_472 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_473 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_474 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_475 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b5a_04_ev4_476 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b5a_04_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5a_04_m11 b5a_04_m12 b5a_04_m22
      b5a_04_m11Col b5a_04_m12Col b5a_04_m22Col
      b5a_04_hsI b5a_04_hσI b5a_04_heI
      4 48 1
      5 1 b5a_04_ev4_boxes = true :=
  b5a_04_ev4_ok_s0 <|
  b5a_04_ev4_ok_s1 <|
  b5a_04_ev4_ok_s2 <|
  b5a_04_ev4_ok_s3 <|
  b5a_04_ev4_ok_s4 <|
  b5a_04_ev4_ok_s5 <|
  b5a_04_ev4_ok_s6 <|
  b5a_04_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
