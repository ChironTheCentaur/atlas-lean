/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB404bCore

/-!
# Mixed Even Chunk 2 for `[0.517,0.5184]x[1.3425,1.345]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b4_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_04b_ev4_0 :
    b4_04b_evBoxOk 4 ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_1 :
    b4_04b_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_2 :
    b4_04b_evBoxOk 4 ⟨643, 645, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_3 :
    b4_04b_evBoxOk 4 ⟨645, 647, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_4 :
    b4_04b_evBoxOk 4 ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_5 :
    b4_04b_evBoxOk 4 ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_6 :
    b4_04b_evBoxOk 4 ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_7 :
    b4_04b_evBoxOk 4 ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_8 :
    b4_04b_evBoxOk 4 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_9 :
    b4_04b_evBoxOk 4 ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_10 :
    b4_04b_evBoxOk 4 ⟨659, 661, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_11 :
    b4_04b_evBoxOk 4 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_12 :
    b4_04b_evBoxOk 4 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_13 :
    b4_04b_evBoxOk 4 ⟨665, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_14 :
    b4_04b_evBoxOk 4 ⟨667, 669, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_15 :
    b4_04b_evBoxOk 4 ⟨669, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_16 :
    b4_04b_evBoxOk 4 ⟨671, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_17 :
    b4_04b_evBoxOk 4 ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_18 :
    b4_04b_evBoxOk 4 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_19 :
    b4_04b_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_20 :
    b4_04b_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_21 :
    b4_04b_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_22 :
    b4_04b_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_23 :
    b4_04b_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_24 :
    b4_04b_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_25 :
    b4_04b_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_26 :
    b4_04b_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_27 :
    b4_04b_evBoxOk 4 ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_28 :
    b4_04b_evBoxOk 4 ⟨695, 699, 128, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_29 :
    b4_04b_evBoxOk 4 ⟨699, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_30 :
    b4_04b_evBoxOk 4 ⟨703, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_31 :
    b4_04b_evBoxOk 4 ⟨707, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_32 :
    b4_04b_evBoxOk 4 ⟨711, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_33 :
    b4_04b_evBoxOk 4 ⟨715, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_34 :
    b4_04b_evBoxOk 4 ⟨719, 723, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_35 :
    b4_04b_evBoxOk 4 ⟨723, 727, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_36 :
    b4_04b_evBoxOk 4 ⟨727, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_37 :
    b4_04b_evBoxOk 4 ⟨731, 735, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_38 :
    b4_04b_evBoxOk 4 ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_39 :
    b4_04b_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_40 :
    b4_04b_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_41 :
    b4_04b_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_42 :
    b4_04b_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_43 :
    b4_04b_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_44 :
    b4_04b_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_45 :
    b4_04b_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_46 :
    b4_04b_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_47 :
    b4_04b_evBoxOk 4 ⟨771, 775, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_48 :
    b4_04b_evBoxOk 4 ⟨775, 779, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_49 :
    b4_04b_evBoxOk 4 ⟨779, 783, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_50 :
    b4_04b_evBoxOk 4 ⟨783, 787, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_51 :
    b4_04b_evBoxOk 4 ⟨787, 791, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_52 :
    b4_04b_evBoxOk 4 ⟨791, 795, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_53 :
    b4_04b_evBoxOk 4 ⟨795, 799, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_54 :
    b4_04b_evBoxOk 4 ⟨799, 803, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_55 :
    b4_04b_evBoxOk 4 ⟨803, 807, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_56 :
    b4_04b_evBoxOk 4 ⟨807, 811, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_57 :
    b4_04b_evBoxOk 4 ⟨811, 815, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_58 :
    b4_04b_evBoxOk 4 ⟨815, 819, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_59 :
    b4_04b_evBoxOk 4 ⟨819, 823, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_60 :
    b4_04b_evBoxOk 4 ⟨823, 827, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_61 :
    b4_04b_evBoxOk 4 ⟨827, 831, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_62 :
    b4_04b_evBoxOk 4 ⟨831, 835, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_63 :
    b4_04b_evBoxOk 4 ⟨835, 837, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_64 :
    b4_04b_evBoxOk 4 ⟨837, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_65 :
    b4_04b_evBoxOk 4 ⟨839, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_66 :
    b4_04b_evBoxOk 4 ⟨841, 843, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_67 :
    b4_04b_evBoxOk 4 ⟨843, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_68 :
    b4_04b_evBoxOk 4 ⟨845, 847, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_69 :
    b4_04b_evBoxOk 4 ⟨847, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_70 :
    b4_04b_evBoxOk 4 ⟨849, 851, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_71 :
    b4_04b_evBoxOk 4 ⟨851, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_72 :
    b4_04b_evBoxOk 4 ⟨853, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_73 :
    b4_04b_evBoxOk 4 ⟨855, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_74 :
    b4_04b_evBoxOk 4 ⟨857, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_75 :
    b4_04b_evBoxOk 4 ⟨859, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_76 :
    b4_04b_evBoxOk 4 ⟨861, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_77 :
    b4_04b_evBoxOk 4 ⟨863, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_78 :
    b4_04b_evBoxOk 4 ⟨865, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_79 :
    b4_04b_evBoxOk 4 ⟨867, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_80 :
    b4_04b_evBoxOk 4 ⟨869, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_81 :
    b4_04b_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_82 :
    b4_04b_evBoxOk 4 ⟨873, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_83 :
    b4_04b_evBoxOk 4 ⟨875, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_84 :
    b4_04b_evBoxOk 4 ⟨877, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_85 :
    b4_04b_evBoxOk 4 ⟨879, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_86 :
    b4_04b_evBoxOk 4 ⟨881, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_87 :
    b4_04b_evBoxOk 4 ⟨883, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_88 :
    b4_04b_evBoxOk 4 ⟨885, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_89 :
    b4_04b_evBoxOk 4 ⟨887, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_90 :
    b4_04b_evBoxOk 4 ⟨889, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_91 :
    b4_04b_evBoxOk 4 ⟨891, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_92 :
    b4_04b_evBoxOk 4 ⟨893, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_93 :
    b4_04b_evBoxOk 4 ⟨895, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_94 :
    b4_04b_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_95 :
    b4_04b_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_96 :
    b4_04b_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_97 :
    b4_04b_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_98 :
    b4_04b_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_99 :
    b4_04b_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_100 :
    b4_04b_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_101 :
    b4_04b_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_102 :
    b4_04b_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_103 :
    b4_04b_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_104 :
    b4_04b_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_105 :
    b4_04b_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_106 :
    b4_04b_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_107 :
    b4_04b_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_108 :
    b4_04b_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_109 :
    b4_04b_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_110 :
    b4_04b_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_111 :
    b4_04b_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_112 :
    b4_04b_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_113 :
    b4_04b_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_114 :
    b4_04b_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_115 :
    b4_04b_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_116 :
    b4_04b_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_117 :
    b4_04b_evBoxOk 4 ⟨943, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_118 :
    b4_04b_evBoxOk 4 ⟨945, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_119 :
    b4_04b_evBoxOk 4 ⟨947, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_120 :
    b4_04b_evBoxOk 4 ⟨949, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_121 :
    b4_04b_evBoxOk 4 ⟨951, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_122 :
    b4_04b_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_123 :
    b4_04b_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_124 :
    b4_04b_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_125 :
    b4_04b_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_126 :
    b4_04b_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_127 :
    b4_04b_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_128 :
    b4_04b_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_129 :
    b4_04b_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_130 :
    b4_04b_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_131 :
    b4_04b_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_132 :
    b4_04b_evBoxOk 4 ⟨973, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_133 :
    b4_04b_evBoxOk 4 ⟨975, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_134 :
    b4_04b_evBoxOk 4 ⟨977, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_135 :
    b4_04b_evBoxOk 4 ⟨979, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_136 :
    b4_04b_evBoxOk 4 ⟨981, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_137 :
    b4_04b_evBoxOk 4 ⟨983, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_138 :
    b4_04b_evBoxOk 4 ⟨985, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_139 :
    b4_04b_evBoxOk 4 ⟨987, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_140 :
    b4_04b_evBoxOk 4 ⟨989, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_141 :
    b4_04b_evBoxOk 4 ⟨991, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_142 :
    b4_04b_evBoxOk 4 ⟨993, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_143 :
    b4_04b_evBoxOk 4 ⟨995, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_144 :
    b4_04b_evBoxOk 4 ⟨997, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_145 :
    b4_04b_evBoxOk 4 ⟨999, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_146 :
    b4_04b_evBoxOk 4 ⟨1001, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_147 :
    b4_04b_evBoxOk 4 ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_148 :
    b4_04b_evBoxOk 4 ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_149 :
    b4_04b_evBoxOk 4 ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_150 :
    b4_04b_evBoxOk 4 ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_151 :
    b4_04b_evBoxOk 4 ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_152 :
    b4_04b_evBoxOk 4 ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_153 :
    b4_04b_evBoxOk 4 ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_154 :
    b4_04b_evBoxOk 4 ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_155 :
    b4_04b_evBoxOk 4 ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_156 :
    b4_04b_evBoxOk 4 ⟨1021, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_157 :
    b4_04b_evBoxOk 4 ⟨1023, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_158 :
    b4_04b_evBoxOk 4 ⟨1025, 1027, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_159 :
    b4_04b_evBoxOk 4 ⟨1027, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_160 :
    b4_04b_evBoxOk 4 ⟨1029, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_161 :
    b4_04b_evBoxOk 4 ⟨1031, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_162 :
    b4_04b_evBoxOk 4 ⟨1033, 1035, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_163 :
    b4_04b_evBoxOk 4 ⟨1035, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_164 :
    b4_04b_evBoxOk 4 ⟨1037, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_165 :
    b4_04b_evBoxOk 4 ⟨1039, 1041, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_166 :
    b4_04b_evBoxOk 4 ⟨1041, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_167 :
    b4_04b_evBoxOk 4 ⟨1043, 1045, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_168 :
    b4_04b_evBoxOk 4 ⟨1045, 1047, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_169 :
    b4_04b_evBoxOk 4 ⟨1047, 1049, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_170 :
    b4_04b_evBoxOk 4 ⟨1049, 1051, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_171 :
    b4_04b_evBoxOk 4 ⟨1051, 1053, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_172 :
    b4_04b_evBoxOk 4 ⟨1053, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_173 :
    b4_04b_evBoxOk 4 ⟨1055, 1057, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_174 :
    b4_04b_evBoxOk 4 ⟨1057, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_175 :
    b4_04b_evBoxOk 4 ⟨1059, 1061, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_176 :
    b4_04b_evBoxOk 4 ⟨1061, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_177 :
    b4_04b_evBoxOk 4 ⟨1063, 1065, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_178 :
    b4_04b_evBoxOk 4 ⟨1065, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_179 :
    b4_04b_evBoxOk 4 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_180 :
    b4_04b_evBoxOk 4 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_181 :
    b4_04b_evBoxOk 4 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_182 :
    b4_04b_evBoxOk 4 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_183 :
    b4_04b_evBoxOk 4 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_184 :
    b4_04b_evBoxOk 4 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_185 :
    b4_04b_evBoxOk 4 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_186 :
    b4_04b_evBoxOk 4 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_187 :
    b4_04b_evBoxOk 4 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_188 :
    b4_04b_evBoxOk 4 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_189 :
    b4_04b_evBoxOk 4 ⟨1087, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_190 :
    b4_04b_evBoxOk 4 ⟨1089, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_191 :
    b4_04b_evBoxOk 4 ⟨1091, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_192 :
    b4_04b_evBoxOk 4 ⟨1093, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_193 :
    b4_04b_evBoxOk 4 ⟨1095, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_194 :
    b4_04b_evBoxOk 4 ⟨1097, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_195 :
    b4_04b_evBoxOk 4 ⟨1099, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_196 :
    b4_04b_evBoxOk 4 ⟨1101, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_197 :
    b4_04b_evBoxOk 4 ⟨1103, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_198 :
    b4_04b_evBoxOk 4 ⟨1105, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_199 :
    b4_04b_evBoxOk 4 ⟨1107, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_200 :
    b4_04b_evBoxOk 4 ⟨1109, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_201 :
    b4_04b_evBoxOk 4 ⟨1111, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_202 :
    b4_04b_evBoxOk 4 ⟨1113, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_203 :
    b4_04b_evBoxOk 4 ⟨1115, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_204 :
    b4_04b_evBoxOk 4 ⟨1117, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_205 :
    b4_04b_evBoxOk 4 ⟨1119, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_206 :
    b4_04b_evBoxOk 4 ⟨1121, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_207 :
    b4_04b_evBoxOk 4 ⟨1123, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_208 :
    b4_04b_evBoxOk 4 ⟨1125, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_209 :
    b4_04b_evBoxOk 4 ⟨1127, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_210 :
    b4_04b_evBoxOk 4 ⟨1129, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_211 :
    b4_04b_evBoxOk 4 ⟨1131, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_212 :
    b4_04b_evBoxOk 4 ⟨1133, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_213 :
    b4_04b_evBoxOk 4 ⟨1135, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_214 :
    b4_04b_evBoxOk 4 ⟨1137, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_215 :
    b4_04b_evBoxOk 4 ⟨1139, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_216 :
    b4_04b_evBoxOk 4 ⟨1141, 1145, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_217 :
    b4_04b_evBoxOk 4 ⟨1145, 1149, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_218 :
    b4_04b_evBoxOk 4 ⟨1149, 1153, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_219 :
    b4_04b_evBoxOk 4 ⟨1153, 1157, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_220 :
    b4_04b_evBoxOk 4 ⟨1157, 1161, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_221 :
    b4_04b_evBoxOk 4 ⟨1161, 1165, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_222 :
    b4_04b_evBoxOk 4 ⟨1165, 1169, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_223 :
    b4_04b_evBoxOk 4 ⟨1169, 1173, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_224 :
    b4_04b_evBoxOk 4 ⟨1173, 1177, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_225 :
    b4_04b_evBoxOk 4 ⟨1177, 1181, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_226 :
    b4_04b_evBoxOk 4 ⟨1181, 1185, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_227 :
    b4_04b_evBoxOk 4 ⟨1185, 1189, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_228 :
    b4_04b_evBoxOk 4 ⟨1189, 1193, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_229 :
    b4_04b_evBoxOk 4 ⟨1193, 1197, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_230 :
    b4_04b_evBoxOk 4 ⟨1197, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_231 :
    b4_04b_evBoxOk 4 ⟨1201, 1205, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_232 :
    b4_04b_evBoxOk 4 ⟨1205, 1209, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_233 :
    b4_04b_evBoxOk 4 ⟨1209, 1213, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_234 :
    b4_04b_evBoxOk 4 ⟨1213, 1217, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_235 :
    b4_04b_evBoxOk 4 ⟨1217, 1221, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_236 :
    b4_04b_evBoxOk 4 ⟨1221, 1225, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_237 :
    b4_04b_evBoxOk 4 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_238 :
    b4_04b_evBoxOk 4 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_239 :
    b4_04b_evBoxOk 4 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_240 :
    b4_04b_evBoxOk 4 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_241 :
    b4_04b_evBoxOk 4 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_242 :
    b4_04b_evBoxOk 4 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_243 :
    b4_04b_evBoxOk 4 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_244 :
    b4_04b_evBoxOk 4 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_245 :
    b4_04b_evBoxOk 4 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_246 :
    b4_04b_evBoxOk 4 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_247 :
    b4_04b_evBoxOk 4 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_248 :
    b4_04b_evBoxOk 4 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_249 :
    b4_04b_evBoxOk 4 ⟨1273, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_250 :
    b4_04b_evBoxOk 4 ⟨1277, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_251 :
    b4_04b_evBoxOk 4 ⟨1281, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_252 :
    b4_04b_evBoxOk 4 ⟨1285, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_253 :
    b4_04b_evBoxOk 4 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_254 :
    b4_04b_evBoxOk 4 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_255 :
    b4_04b_evBoxOk 4 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_256 :
    b4_04b_evBoxOk 4 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_257 :
    b4_04b_evBoxOk 4 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_258 :
    b4_04b_evBoxOk 4 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_259 :
    b4_04b_evBoxOk 4 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_260 :
    b4_04b_evBoxOk 4 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_261 :
    b4_04b_evBoxOk 4 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_262 :
    b4_04b_evBoxOk 4 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_263 :
    b4_04b_evBoxOk 4 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_264 :
    b4_04b_evBoxOk 4 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_265 :
    b4_04b_evBoxOk 4 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_266 :
    b4_04b_evBoxOk 4 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_267 :
    b4_04b_evBoxOk 4 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_268 :
    b4_04b_evBoxOk 4 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_269 :
    b4_04b_evBoxOk 4 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_270 :
    b4_04b_evBoxOk 4 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_271 :
    b4_04b_evBoxOk 4 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_272 :
    b4_04b_evBoxOk 4 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_273 :
    b4_04b_evBoxOk 4 ⟨1369, 1373, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_274 :
    b4_04b_evBoxOk 4 ⟨1373, 1381, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_275 :
    b4_04b_evBoxOk 4 ⟨1381, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_276 :
    b4_04b_evBoxOk 4 ⟨1389, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_277 :
    b4_04b_evBoxOk 4 ⟨1397, 1405, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_278 :
    b4_04b_evBoxOk 4 ⟨1405, 1413, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_279 :
    b4_04b_evBoxOk 4 ⟨1413, 1421, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_280 :
    b4_04b_evBoxOk 4 ⟨1421, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_281 :
    b4_04b_evBoxOk 4 ⟨1429, 1437, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_282 :
    b4_04b_evBoxOk 4 ⟨1437, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_283 :
    b4_04b_evBoxOk 4 ⟨1445, 1453, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_284 :
    b4_04b_evBoxOk 4 ⟨1453, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_285 :
    b4_04b_evBoxOk 4 ⟨1461, 1469, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_286 :
    b4_04b_evBoxOk 4 ⟨1469, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_287 :
    b4_04b_evBoxOk 4 ⟨1477, 1485, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_288 :
    b4_04b_evBoxOk 4 ⟨1485, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_289 :
    b4_04b_evBoxOk 4 ⟨1493, 1501, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_290 :
    b4_04b_evBoxOk 4 ⟨1501, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_291 :
    b4_04b_evBoxOk 4 ⟨1509, 1517, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_292 :
    b4_04b_evBoxOk 4 ⟨1517, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_293 :
    b4_04b_evBoxOk 4 ⟨1525, 1533, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_294 :
    b4_04b_evBoxOk 4 ⟨1533, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_295 :
    b4_04b_evBoxOk 4 ⟨1541, 1549, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_296 :
    b4_04b_evBoxOk 4 ⟨1549, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_297 :
    b4_04b_evBoxOk 4 ⟨1557, 1565, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_298 :
    b4_04b_evBoxOk 4 ⟨1565, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_299 :
    b4_04b_evBoxOk 4 ⟨1573, 1581, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_300 :
    b4_04b_evBoxOk 4 ⟨1581, 1597, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_301 :
    b4_04b_evBoxOk 4 ⟨1597, 1613, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_302 :
    b4_04b_evBoxOk 4 ⟨1613, 1629, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_303 :
    b4_04b_evBoxOk 4 ⟨1629, 1645, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_304 :
    b4_04b_evBoxOk 4 ⟨1645, 1661, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_305 :
    b4_04b_evBoxOk 4 ⟨1661, 1677, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_306 :
    b4_04b_evBoxOk 4 ⟨1677, 1693, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_307 :
    b4_04b_evBoxOk 4 ⟨1693, 1709, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_308 :
    b4_04b_evBoxOk 4 ⟨1709, 1725, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_309 :
    b4_04b_evBoxOk 4 ⟨1725, 1741, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_310 :
    b4_04b_evBoxOk 4 ⟨1741, 1757, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_311 :
    b4_04b_evBoxOk 4 ⟨1757, 1773, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_312 :
    b4_04b_evBoxOk 4 ⟨1773, 1789, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_313 :
    b4_04b_evBoxOk 4 ⟨1789, 1805, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_314 :
    b4_04b_evBoxOk 4 ⟨1805, 1821, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_315 :
    b4_04b_evBoxOk 4 ⟨1821, 1837, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_316 :
    b4_04b_evBoxOk 4 ⟨1837, 1853, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_317 :
    b4_04b_evBoxOk 4 ⟨1853, 1869, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_318 :
    b4_04b_evBoxOk 4 ⟨1869, 1885, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_319 :
    b4_04b_evBoxOk 4 ⟨1885, 1901, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_320 :
    b4_04b_evBoxOk 4 ⟨1901, 1917, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_321 :
    b4_04b_evBoxOk 4 ⟨1917, 1933, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_322 :
    b4_04b_evBoxOk 4 ⟨1933, 1965, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_323 :
    b4_04b_evBoxOk 4 ⟨1965, 1997, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_324 :
    b4_04b_evBoxOk 4 ⟨1997, 2029, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_325 :
    b4_04b_evBoxOk 4 ⟨2029, 2061, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_326 :
    b4_04b_evBoxOk 4 ⟨2061, 2093, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_327 :
    b4_04b_evBoxOk 4 ⟨2093, 2125, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_328 :
    b4_04b_evBoxOk 4 ⟨2125, 2157, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_329 :
    b4_04b_evBoxOk 4 ⟨2157, 2189, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_330 :
    b4_04b_evBoxOk 4 ⟨2189, 2221, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_331 :
    b4_04b_evBoxOk 4 ⟨2221, 2253, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_332 :
    b4_04b_evBoxOk 4 ⟨2253, 2285, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_333 :
    b4_04b_evBoxOk 4 ⟨2285, 2317, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_334 :
    b4_04b_evBoxOk 4 ⟨2317, 2349, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_335 :
    b4_04b_evBoxOk 4 ⟨2349, 2381, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_336 :
    b4_04b_evBoxOk 4 ⟨2381, 2413, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_337 :
    b4_04b_evBoxOk 4 ⟨2413, 2445, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_338 :
    b4_04b_evBoxOk 4 ⟨2445, 2477, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_339 :
    b4_04b_evBoxOk 4 ⟨2477, 2509, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_340 :
    b4_04b_evBoxOk 4 ⟨2509, 2541, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_341 :
    b4_04b_evBoxOk 4 ⟨2541, 2573, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_342 :
    b4_04b_evBoxOk 4 ⟨2573, 2605, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_343 :
    b4_04b_evBoxOk 4 ⟨2605, 2669, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_344 :
    b4_04b_evBoxOk 4 ⟨2669, 2733, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_345 :
    b4_04b_evBoxOk 4 ⟨2733, 2797, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_346 :
    b4_04b_evBoxOk 4 ⟨2797, 2861, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_347 :
    b4_04b_evBoxOk 4 ⟨2861, 2925, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_348 :
    b4_04b_evBoxOk 4 ⟨2925, 2989, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_349 :
    b4_04b_evBoxOk 4 ⟨2989, 3053, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_350 :
    b4_04b_evBoxOk 4 ⟨3053, 3117, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_351 :
    b4_04b_evBoxOk 4 ⟨3117, 3181, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_352 :
    b4_04b_evBoxOk 4 ⟨3181, 3245, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_353 :
    b4_04b_evBoxOk 4 ⟨3245, 3309, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_354 :
    b4_04b_evBoxOk 4 ⟨3309, 3373, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_355 :
    b4_04b_evBoxOk 4 ⟨3373, 3437, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_356 :
    b4_04b_evBoxOk 4 ⟨3437, 3501, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_357 :
    b4_04b_evBoxOk 4 ⟨3501, 3565, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_358 :
    b4_04b_evBoxOk 4 ⟨3565, 3629, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_359 :
    b4_04b_evBoxOk 4 ⟨3629, 3693, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_360 :
    b4_04b_evBoxOk 4 ⟨3693, 3757, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_361 :
    b4_04b_evBoxOk 4 ⟨3757, 3821, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_362 :
    b4_04b_evBoxOk 4 ⟨3821, 3885, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_363 :
    b4_04b_evBoxOk 4 ⟨3885, 3949, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_364 :
    b4_04b_evBoxOk 4 ⟨3949, 4077, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_365 :
    b4_04b_evBoxOk 4 ⟨4077, 4205, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_366 :
    b4_04b_evBoxOk 4 ⟨4205, 4333, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_367 :
    b4_04b_evBoxOk 4 ⟨4333, 4461, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_368 :
    b4_04b_evBoxOk 4 ⟨4461, 4589, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_369 :
    b4_04b_evBoxOk 4 ⟨4589, 4717, 128, 7, 4, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_370 :
    b4_04b_evBoxOk 4 ⟨4717, 4845, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_371 :
    b4_04b_evBoxOk 4 ⟨4845, 4973, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_372 :
    b4_04b_evBoxOk 4 ⟨4973, 5101, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_373 :
    b4_04b_evBoxOk 4 ⟨5101, 5229, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_374 :
    b4_04b_evBoxOk 4 ⟨5229, 5357, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_375 :
    b4_04b_evBoxOk 4 ⟨5357, 5485, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_376 :
    b4_04b_evBoxOk 4 ⟨5485, 5613, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_377 :
    b4_04b_evBoxOk 4 ⟨5613, 5741, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_378 :
    b4_04b_evBoxOk 4 ⟨5741, 5869, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_379 :
    b4_04b_evBoxOk 4 ⟨5869, 5997, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_380 :
    b4_04b_evBoxOk 4 ⟨5997, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b4_04b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      823 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      5 1 (b4_04b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_59 <|
  hr
private theorem b4_04b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      949 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      823 128 (b4_04b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_119 <|
  hr
private theorem b4_04b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      1069 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      949 128 (b4_04b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_179 <|
  hr
private theorem b4_04b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      1237 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      1069 128 (b4_04b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_239 <|
  hr
private theorem b4_04b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      1581 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      1237 128 (b4_04b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_299 <|
  hr
private theorem b4_04b_ev4_ok_s5 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      3693 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      1581 128 (b4_04b_ev4_boxes_c5 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_357 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_358 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_359 <|
  hr
private theorem b4_04b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      3693 128 b4_04b_ev4_boxes_c6 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_360 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_361 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_362 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_363 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_364 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_365 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_366 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_367 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_368 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_369 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_370 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_371 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_372 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_373 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_374 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_375 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_376 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_377 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_378 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_379 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b4_04b_ev4_380 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b4_04b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_04b_m11 b4_04b_m12 b4_04b_m22
      b4_04b_m11Col b4_04b_m12Col b4_04b_m22Col
      b4_04b_hsI b4_04b_hσI b4_04b_heI
      4 48 1
      5 1 b4_04b_ev4_boxes = true :=
  b4_04b_ev4_ok_s0 <|
  b4_04b_ev4_ok_s1 <|
  b4_04b_ev4_ok_s2 <|
  b4_04b_ev4_ok_s3 <|
  b4_04b_ev4_ok_s4 <|
  b4_04b_ev4_ok_s5 <|
  b4_04b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
