/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR2L00Core

/-!
# Mixed Even Chunk 2 for `[0.51425,0.5145]x[1.3695,1.37075]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `hr2l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr2l_00_ev4_0 :
    hr2l_00_evBoxOk 4 ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_1 :
    hr2l_00_evBoxOk 4 ⟨641, 643, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_2 :
    hr2l_00_evBoxOk 4 ⟨643, 647, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_3 :
    hr2l_00_evBoxOk 4 ⟨647, 651, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_4 :
    hr2l_00_evBoxOk 4 ⟨651, 655, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_5 :
    hr2l_00_evBoxOk 4 ⟨655, 659, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_6 :
    hr2l_00_evBoxOk 4 ⟨659, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_7 :
    hr2l_00_evBoxOk 4 ⟨663, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_8 :
    hr2l_00_evBoxOk 4 ⟨667, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_9 :
    hr2l_00_evBoxOk 4 ⟨671, 673, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_10 :
    hr2l_00_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_11 :
    hr2l_00_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_12 :
    hr2l_00_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_13 :
    hr2l_00_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_14 :
    hr2l_00_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_15 :
    hr2l_00_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_16 :
    hr2l_00_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_17 :
    hr2l_00_evBoxOk 4 ⟨687, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_18 :
    hr2l_00_evBoxOk 4 ⟨689, 691, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_19 :
    hr2l_00_evBoxOk 4 ⟨691, 693, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_20 :
    hr2l_00_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_21 :
    hr2l_00_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_22 :
    hr2l_00_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_23 :
    hr2l_00_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_24 :
    hr2l_00_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_25 :
    hr2l_00_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_26 :
    hr2l_00_evBoxOk 4 ⟨699, 700, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_27 :
    hr2l_00_evBoxOk 4 ⟨700, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_28 :
    hr2l_00_evBoxOk 4 ⟨701, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_29 :
    hr2l_00_evBoxOk 4 ⟨703, 705, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_30 :
    hr2l_00_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_31 :
    hr2l_00_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_32 :
    hr2l_00_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_33 :
    hr2l_00_evBoxOk 4 ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_34 :
    hr2l_00_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_35 :
    hr2l_00_evBoxOk 4 ⟨715, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_36 :
    hr2l_00_evBoxOk 4 ⟨717, 719, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_37 :
    hr2l_00_evBoxOk 4 ⟨719, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_38 :
    hr2l_00_evBoxOk 4 ⟨721, 723, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_39 :
    hr2l_00_evBoxOk 4 ⟨723, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_40 :
    hr2l_00_evBoxOk 4 ⟨725, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_41 :
    hr2l_00_evBoxOk 4 ⟨727, 729, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_42 :
    hr2l_00_evBoxOk 4 ⟨729, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_43 :
    hr2l_00_evBoxOk 4 ⟨731, 733, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_44 :
    hr2l_00_evBoxOk 4 ⟨733, 737, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_45 :
    hr2l_00_evBoxOk 4 ⟨737, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_46 :
    hr2l_00_evBoxOk 4 ⟨741, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_47 :
    hr2l_00_evBoxOk 4 ⟨745, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_48 :
    hr2l_00_evBoxOk 4 ⟨749, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_49 :
    hr2l_00_evBoxOk 4 ⟨753, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_50 :
    hr2l_00_evBoxOk 4 ⟨757, 761, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_51 :
    hr2l_00_evBoxOk 4 ⟨761, 765, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_52 :
    hr2l_00_evBoxOk 4 ⟨765, 769, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_53 :
    hr2l_00_evBoxOk 4 ⟨769, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_54 :
    hr2l_00_evBoxOk 4 ⟨773, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_55 :
    hr2l_00_evBoxOk 4 ⟨777, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_56 :
    hr2l_00_evBoxOk 4 ⟨781, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_57 :
    hr2l_00_evBoxOk 4 ⟨785, 789, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_58 :
    hr2l_00_evBoxOk 4 ⟨789, 793, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_59 :
    hr2l_00_evBoxOk 4 ⟨793, 797, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_60 :
    hr2l_00_evBoxOk 4 ⟨797, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_61 :
    hr2l_00_evBoxOk 4 ⟨801, 805, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_62 :
    hr2l_00_evBoxOk 4 ⟨805, 809, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_63 :
    hr2l_00_evBoxOk 4 ⟨809, 813, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_64 :
    hr2l_00_evBoxOk 4 ⟨813, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_65 :
    hr2l_00_evBoxOk 4 ⟨817, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_66 :
    hr2l_00_evBoxOk 4 ⟨821, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_67 :
    hr2l_00_evBoxOk 4 ⟨825, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_68 :
    hr2l_00_evBoxOk 4 ⟨829, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_69 :
    hr2l_00_evBoxOk 4 ⟨833, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_70 :
    hr2l_00_evBoxOk 4 ⟨837, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_71 :
    hr2l_00_evBoxOk 4 ⟨841, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_72 :
    hr2l_00_evBoxOk 4 ⟨845, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_73 :
    hr2l_00_evBoxOk 4 ⟨849, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_74 :
    hr2l_00_evBoxOk 4 ⟨853, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_75 :
    hr2l_00_evBoxOk 4 ⟨857, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_76 :
    hr2l_00_evBoxOk 4 ⟨861, 865, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_77 :
    hr2l_00_evBoxOk 4 ⟨865, 867, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_78 :
    hr2l_00_evBoxOk 4 ⟨867, 869, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_79 :
    hr2l_00_evBoxOk 4 ⟨869, 871, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_80 :
    hr2l_00_evBoxOk 4 ⟨871, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_81 :
    hr2l_00_evBoxOk 4 ⟨873, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_82 :
    hr2l_00_evBoxOk 4 ⟨875, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_83 :
    hr2l_00_evBoxOk 4 ⟨877, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_84 :
    hr2l_00_evBoxOk 4 ⟨879, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_85 :
    hr2l_00_evBoxOk 4 ⟨881, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_86 :
    hr2l_00_evBoxOk 4 ⟨883, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_87 :
    hr2l_00_evBoxOk 4 ⟨885, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_88 :
    hr2l_00_evBoxOk 4 ⟨887, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_89 :
    hr2l_00_evBoxOk 4 ⟨889, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_90 :
    hr2l_00_evBoxOk 4 ⟨891, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_91 :
    hr2l_00_evBoxOk 4 ⟨893, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_92 :
    hr2l_00_evBoxOk 4 ⟨895, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_93 :
    hr2l_00_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_94 :
    hr2l_00_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_95 :
    hr2l_00_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_96 :
    hr2l_00_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_97 :
    hr2l_00_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_98 :
    hr2l_00_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_99 :
    hr2l_00_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_100 :
    hr2l_00_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_101 :
    hr2l_00_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_102 :
    hr2l_00_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_103 :
    hr2l_00_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_104 :
    hr2l_00_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_105 :
    hr2l_00_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_106 :
    hr2l_00_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_107 :
    hr2l_00_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_108 :
    hr2l_00_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_109 :
    hr2l_00_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_110 :
    hr2l_00_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_111 :
    hr2l_00_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_112 :
    hr2l_00_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_113 :
    hr2l_00_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_114 :
    hr2l_00_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_115 :
    hr2l_00_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_116 :
    hr2l_00_evBoxOk 4 ⟨943, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_117 :
    hr2l_00_evBoxOk 4 ⟨945, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_118 :
    hr2l_00_evBoxOk 4 ⟨947, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_119 :
    hr2l_00_evBoxOk 4 ⟨949, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_120 :
    hr2l_00_evBoxOk 4 ⟨951, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_121 :
    hr2l_00_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_122 :
    hr2l_00_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_123 :
    hr2l_00_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_124 :
    hr2l_00_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_125 :
    hr2l_00_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_126 :
    hr2l_00_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_127 :
    hr2l_00_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_128 :
    hr2l_00_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_129 :
    hr2l_00_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_130 :
    hr2l_00_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_131 :
    hr2l_00_evBoxOk 4 ⟨973, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_132 :
    hr2l_00_evBoxOk 4 ⟨975, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_133 :
    hr2l_00_evBoxOk 4 ⟨977, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_134 :
    hr2l_00_evBoxOk 4 ⟨979, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_135 :
    hr2l_00_evBoxOk 4 ⟨981, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_136 :
    hr2l_00_evBoxOk 4 ⟨983, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_137 :
    hr2l_00_evBoxOk 4 ⟨985, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_138 :
    hr2l_00_evBoxOk 4 ⟨987, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_139 :
    hr2l_00_evBoxOk 4 ⟨989, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_140 :
    hr2l_00_evBoxOk 4 ⟨991, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_141 :
    hr2l_00_evBoxOk 4 ⟨993, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_142 :
    hr2l_00_evBoxOk 4 ⟨995, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_143 :
    hr2l_00_evBoxOk 4 ⟨997, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_144 :
    hr2l_00_evBoxOk 4 ⟨999, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_145 :
    hr2l_00_evBoxOk 4 ⟨1001, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_146 :
    hr2l_00_evBoxOk 4 ⟨1003, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_147 :
    hr2l_00_evBoxOk 4 ⟨1005, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_148 :
    hr2l_00_evBoxOk 4 ⟨1007, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_149 :
    hr2l_00_evBoxOk 4 ⟨1009, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_150 :
    hr2l_00_evBoxOk 4 ⟨1011, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_151 :
    hr2l_00_evBoxOk 4 ⟨1013, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_152 :
    hr2l_00_evBoxOk 4 ⟨1015, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_153 :
    hr2l_00_evBoxOk 4 ⟨1017, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_154 :
    hr2l_00_evBoxOk 4 ⟨1019, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_155 :
    hr2l_00_evBoxOk 4 ⟨1021, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_156 :
    hr2l_00_evBoxOk 4 ⟨1023, 1027, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_157 :
    hr2l_00_evBoxOk 4 ⟨1027, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_158 :
    hr2l_00_evBoxOk 4 ⟨1031, 1035, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_159 :
    hr2l_00_evBoxOk 4 ⟨1035, 1039, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_160 :
    hr2l_00_evBoxOk 4 ⟨1039, 1043, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_161 :
    hr2l_00_evBoxOk 4 ⟨1043, 1047, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_162 :
    hr2l_00_evBoxOk 4 ⟨1047, 1051, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_163 :
    hr2l_00_evBoxOk 4 ⟨1051, 1055, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_164 :
    hr2l_00_evBoxOk 4 ⟨1055, 1059, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_165 :
    hr2l_00_evBoxOk 4 ⟨1059, 1063, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_166 :
    hr2l_00_evBoxOk 4 ⟨1063, 1067, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_167 :
    hr2l_00_evBoxOk 4 ⟨1067, 1071, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_168 :
    hr2l_00_evBoxOk 4 ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_169 :
    hr2l_00_evBoxOk 4 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_170 :
    hr2l_00_evBoxOk 4 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_171 :
    hr2l_00_evBoxOk 4 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_172 :
    hr2l_00_evBoxOk 4 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_173 :
    hr2l_00_evBoxOk 4 ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_174 :
    hr2l_00_evBoxOk 4 ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_175 :
    hr2l_00_evBoxOk 4 ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_176 :
    hr2l_00_evBoxOk 4 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_177 :
    hr2l_00_evBoxOk 4 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_178 :
    hr2l_00_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_179 :
    hr2l_00_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_180 :
    hr2l_00_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_181 :
    hr2l_00_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_182 :
    hr2l_00_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_183 :
    hr2l_00_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_184 :
    hr2l_00_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_185 :
    hr2l_00_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_186 :
    hr2l_00_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_187 :
    hr2l_00_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_188 :
    hr2l_00_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_189 :
    hr2l_00_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_190 :
    hr2l_00_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_191 :
    hr2l_00_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_192 :
    hr2l_00_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_193 :
    hr2l_00_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_194 :
    hr2l_00_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_195 :
    hr2l_00_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_196 :
    hr2l_00_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_197 :
    hr2l_00_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_198 :
    hr2l_00_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_199 :
    hr2l_00_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_200 :
    hr2l_00_evBoxOk 4 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_201 :
    hr2l_00_evBoxOk 4 ⟨1203, 1207, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_202 :
    hr2l_00_evBoxOk 4 ⟨1207, 1211, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_203 :
    hr2l_00_evBoxOk 4 ⟨1211, 1215, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_204 :
    hr2l_00_evBoxOk 4 ⟨1215, 1219, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_205 :
    hr2l_00_evBoxOk 4 ⟨1219, 1223, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_206 :
    hr2l_00_evBoxOk 4 ⟨1223, 1227, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_207 :
    hr2l_00_evBoxOk 4 ⟨1227, 1231, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_208 :
    hr2l_00_evBoxOk 4 ⟨1231, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_209 :
    hr2l_00_evBoxOk 4 ⟨1235, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_210 :
    hr2l_00_evBoxOk 4 ⟨1239, 1243, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_211 :
    hr2l_00_evBoxOk 4 ⟨1243, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_212 :
    hr2l_00_evBoxOk 4 ⟨1245, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_213 :
    hr2l_00_evBoxOk 4 ⟨1247, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_214 :
    hr2l_00_evBoxOk 4 ⟨1249, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_215 :
    hr2l_00_evBoxOk 4 ⟨1251, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_216 :
    hr2l_00_evBoxOk 4 ⟨1253, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_217 :
    hr2l_00_evBoxOk 4 ⟨1255, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_218 :
    hr2l_00_evBoxOk 4 ⟨1257, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_219 :
    hr2l_00_evBoxOk 4 ⟨1259, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_220 :
    hr2l_00_evBoxOk 4 ⟨1261, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_221 :
    hr2l_00_evBoxOk 4 ⟨1263, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_222 :
    hr2l_00_evBoxOk 4 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_223 :
    hr2l_00_evBoxOk 4 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_224 :
    hr2l_00_evBoxOk 4 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_225 :
    hr2l_00_evBoxOk 4 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_226 :
    hr2l_00_evBoxOk 4 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_227 :
    hr2l_00_evBoxOk 4 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_228 :
    hr2l_00_evBoxOk 4 ⟨1277, 1279, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_229 :
    hr2l_00_evBoxOk 4 ⟨1279, 1281, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_230 :
    hr2l_00_evBoxOk 4 ⟨1281, 1283, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_231 :
    hr2l_00_evBoxOk 4 ⟨1283, 1285, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_232 :
    hr2l_00_evBoxOk 4 ⟨1285, 1287, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_233 :
    hr2l_00_evBoxOk 4 ⟨1287, 1289, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_234 :
    hr2l_00_evBoxOk 4 ⟨1289, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_235 :
    hr2l_00_evBoxOk 4 ⟨1291, 1293, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_236 :
    hr2l_00_evBoxOk 4 ⟨1293, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_237 :
    hr2l_00_evBoxOk 4 ⟨1295, 1297, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_238 :
    hr2l_00_evBoxOk 4 ⟨1297, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_239 :
    hr2l_00_evBoxOk 4 ⟨1299, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_240 :
    hr2l_00_evBoxOk 4 ⟨1301, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_241 :
    hr2l_00_evBoxOk 4 ⟨1303, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_242 :
    hr2l_00_evBoxOk 4 ⟨1305, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_243 :
    hr2l_00_evBoxOk 4 ⟨1307, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_244 :
    hr2l_00_evBoxOk 4 ⟨1309, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_245 :
    hr2l_00_evBoxOk 4 ⟨1311, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_246 :
    hr2l_00_evBoxOk 4 ⟨1313, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_247 :
    hr2l_00_evBoxOk 4 ⟨1315, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_248 :
    hr2l_00_evBoxOk 4 ⟨1317, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_249 :
    hr2l_00_evBoxOk 4 ⟨1319, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_250 :
    hr2l_00_evBoxOk 4 ⟨1321, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_251 :
    hr2l_00_evBoxOk 4 ⟨1323, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_252 :
    hr2l_00_evBoxOk 4 ⟨1325, 1329, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_253 :
    hr2l_00_evBoxOk 4 ⟨1329, 1333, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_254 :
    hr2l_00_evBoxOk 4 ⟨1333, 1337, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_255 :
    hr2l_00_evBoxOk 4 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_256 :
    hr2l_00_evBoxOk 4 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_257 :
    hr2l_00_evBoxOk 4 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_258 :
    hr2l_00_evBoxOk 4 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_259 :
    hr2l_00_evBoxOk 4 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_260 :
    hr2l_00_evBoxOk 4 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_261 :
    hr2l_00_evBoxOk 4 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_262 :
    hr2l_00_evBoxOk 4 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_263 :
    hr2l_00_evBoxOk 4 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_264 :
    hr2l_00_evBoxOk 4 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_265 :
    hr2l_00_evBoxOk 4 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_266 :
    hr2l_00_evBoxOk 4 ⟨1381, 1385, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_267 :
    hr2l_00_evBoxOk 4 ⟨1385, 1389, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_268 :
    hr2l_00_evBoxOk 4 ⟨1389, 1393, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_269 :
    hr2l_00_evBoxOk 4 ⟨1393, 1397, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_270 :
    hr2l_00_evBoxOk 4 ⟨1397, 1401, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_271 :
    hr2l_00_evBoxOk 4 ⟨1401, 1409, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_272 :
    hr2l_00_evBoxOk 4 ⟨1409, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_273 :
    hr2l_00_evBoxOk 4 ⟨1417, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_274 :
    hr2l_00_evBoxOk 4 ⟨1425, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_275 :
    hr2l_00_evBoxOk 4 ⟨1433, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_276 :
    hr2l_00_evBoxOk 4 ⟨1441, 1449, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_277 :
    hr2l_00_evBoxOk 4 ⟨1449, 1457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_278 :
    hr2l_00_evBoxOk 4 ⟨1457, 1465, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_279 :
    hr2l_00_evBoxOk 4 ⟨1465, 1473, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_280 :
    hr2l_00_evBoxOk 4 ⟨1473, 1481, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_281 :
    hr2l_00_evBoxOk 4 ⟨1481, 1489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_282 :
    hr2l_00_evBoxOk 4 ⟨1489, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_283 :
    hr2l_00_evBoxOk 4 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_284 :
    hr2l_00_evBoxOk 4 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_285 :
    hr2l_00_evBoxOk 4 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_286 :
    hr2l_00_evBoxOk 4 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_287 :
    hr2l_00_evBoxOk 4 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_288 :
    hr2l_00_evBoxOk 4 ⟨1537, 1553, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_289 :
    hr2l_00_evBoxOk 4 ⟨1553, 1569, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_290 :
    hr2l_00_evBoxOk 4 ⟨1569, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_291 :
    hr2l_00_evBoxOk 4 ⟨1585, 1601, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_292 :
    hr2l_00_evBoxOk 4 ⟨1601, 1617, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_293 :
    hr2l_00_evBoxOk 4 ⟨1617, 1633, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_294 :
    hr2l_00_evBoxOk 4 ⟨1633, 1649, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_295 :
    hr2l_00_evBoxOk 4 ⟨1649, 1665, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_296 :
    hr2l_00_evBoxOk 4 ⟨1665, 1681, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_297 :
    hr2l_00_evBoxOk 4 ⟨1681, 1697, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_298 :
    hr2l_00_evBoxOk 4 ⟨1697, 1713, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_299 :
    hr2l_00_evBoxOk 4 ⟨1713, 1729, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_300 :
    hr2l_00_evBoxOk 4 ⟨1729, 1745, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_301 :
    hr2l_00_evBoxOk 4 ⟨1745, 1761, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_302 :
    hr2l_00_evBoxOk 4 ⟨1761, 1777, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_303 :
    hr2l_00_evBoxOk 4 ⟨1777, 1793, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_304 :
    hr2l_00_evBoxOk 4 ⟨1793, 1809, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_305 :
    hr2l_00_evBoxOk 4 ⟨1809, 1841, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_306 :
    hr2l_00_evBoxOk 4 ⟨1841, 1873, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_307 :
    hr2l_00_evBoxOk 4 ⟨1873, 1905, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_308 :
    hr2l_00_evBoxOk 4 ⟨1905, 1937, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_309 :
    hr2l_00_evBoxOk 4 ⟨1937, 1969, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_310 :
    hr2l_00_evBoxOk 4 ⟨1969, 2001, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_311 :
    hr2l_00_evBoxOk 4 ⟨2001, 2033, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_312 :
    hr2l_00_evBoxOk 4 ⟨2033, 2065, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_313 :
    hr2l_00_evBoxOk 4 ⟨2065, 2097, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_314 :
    hr2l_00_evBoxOk 4 ⟨2097, 2129, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_315 :
    hr2l_00_evBoxOk 4 ⟨2129, 2161, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_316 :
    hr2l_00_evBoxOk 4 ⟨2161, 2193, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_317 :
    hr2l_00_evBoxOk 4 ⟨2193, 2225, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_318 :
    hr2l_00_evBoxOk 4 ⟨2225, 2257, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_319 :
    hr2l_00_evBoxOk 4 ⟨2257, 2289, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_320 :
    hr2l_00_evBoxOk 4 ⟨2289, 2321, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_321 :
    hr2l_00_evBoxOk 4 ⟨2321, 2385, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_322 :
    hr2l_00_evBoxOk 4 ⟨2385, 2449, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_323 :
    hr2l_00_evBoxOk 4 ⟨2449, 2513, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_324 :
    hr2l_00_evBoxOk 4 ⟨2513, 2577, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_325 :
    hr2l_00_evBoxOk 4 ⟨2577, 2641, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_326 :
    hr2l_00_evBoxOk 4 ⟨2641, 2705, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_327 :
    hr2l_00_evBoxOk 4 ⟨2705, 2769, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_328 :
    hr2l_00_evBoxOk 4 ⟨2769, 2833, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_329 :
    hr2l_00_evBoxOk 4 ⟨2833, 2897, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_330 :
    hr2l_00_evBoxOk 4 ⟨2897, 2961, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_331 :
    hr2l_00_evBoxOk 4 ⟨2961, 3025, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_332 :
    hr2l_00_evBoxOk 4 ⟨3025, 3089, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_333 :
    hr2l_00_evBoxOk 4 ⟨3089, 3153, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_334 :
    hr2l_00_evBoxOk 4 ⟨3153, 3217, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_335 :
    hr2l_00_evBoxOk 4 ⟨3217, 3281, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_336 :
    hr2l_00_evBoxOk 4 ⟨3281, 3345, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_337 :
    hr2l_00_evBoxOk 4 ⟨3345, 3409, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_338 :
    hr2l_00_evBoxOk 4 ⟨3409, 3537, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_339 :
    hr2l_00_evBoxOk 4 ⟨3537, 3665, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_340 :
    hr2l_00_evBoxOk 4 ⟨3665, 3793, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_341 :
    hr2l_00_evBoxOk 4 ⟨3793, 3921, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_342 :
    hr2l_00_evBoxOk 4 ⟨3921, 4049, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_343 :
    hr2l_00_evBoxOk 4 ⟨4049, 4177, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_344 :
    hr2l_00_evBoxOk 4 ⟨4177, 4305, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_345 :
    hr2l_00_evBoxOk 4 ⟨4305, 4433, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_346 :
    hr2l_00_evBoxOk 4 ⟨4433, 4561, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_347 :
    hr2l_00_evBoxOk 4 ⟨4561, 4689, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_348 :
    hr2l_00_evBoxOk 4 ⟨4689, 4817, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_349 :
    hr2l_00_evBoxOk 4 ⟨4817, 4945, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_350 :
    hr2l_00_evBoxOk 4 ⟨4945, 5073, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_351 :
    hr2l_00_evBoxOk 4 ⟨5073, 5201, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_352 :
    hr2l_00_evBoxOk 4 ⟨5201, 5329, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_353 :
    hr2l_00_evBoxOk 4 ⟨5329, 5457, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_354 :
    hr2l_00_evBoxOk 4 ⟨5457, 5585, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_355 :
    hr2l_00_evBoxOk 4 ⟨5585, 5841, 128, 3, 3, 1⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_356 :
    hr2l_00_evBoxOk 4 ⟨11682, 11985, 256, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_357 :
    hr2l_00_evBoxOk 4 ⟨11985, 12288, 256, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem hr2l_00_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      797 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      5 1 (hr2l_00_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_59 <|
  hr
private theorem hr2l_00_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      951 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      797 128 (hr2l_00_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_119 <|
  hr
private theorem hr2l_00_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      1119 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      951 128 (hr2l_00_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_179 <|
  hr
private theorem hr2l_00_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      1301 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      1119 128 (hr2l_00_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_239 <|
  hr
private theorem hr2l_00_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      1729 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      1301 128 (hr2l_00_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_299 <|
  hr
private theorem hr2l_00_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      1729 128 hr2l_00_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_338 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_339 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_340 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_341 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_342 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_343 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_344 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_345 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_346 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_347 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_348 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_349 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_350 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_351 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_352 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_353 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_354 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_355 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_356 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) hr2l_00_ev4_357 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem hr2l_00_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr2l_00_m11 hr2l_00_m12 hr2l_00_m22
      hr2l_00_m11Col hr2l_00_m12Col hr2l_00_m22Col
      hr2l_00_hsI hr2l_00_hσI hr2l_00_heI
      4 48 1
      5 1 hr2l_00_ev4_boxes = true :=
  hr2l_00_ev4_ok_s0 <|
  hr2l_00_ev4_ok_s1 <|
  hr2l_00_ev4_ok_s2 <|
  hr2l_00_ev4_ok_s3 <|
  hr2l_00_ev4_ok_s4 <|
  hr2l_00_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
