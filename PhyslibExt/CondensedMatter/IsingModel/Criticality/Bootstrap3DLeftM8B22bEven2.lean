/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B22bCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.517]x[1.3125,1.315]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8b_22b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_22b_ev4_0 :
    m8b_22b_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_1 :
    m8b_22b_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_2 :
    m8b_22b_evBoxOk 4 ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_3 :
    m8b_22b_evBoxOk 4 ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_4 :
    m8b_22b_evBoxOk 4 ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_5 :
    m8b_22b_evBoxOk 4 ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_6 :
    m8b_22b_evBoxOk 4 ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_7 :
    m8b_22b_evBoxOk 4 ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_8 :
    m8b_22b_evBoxOk 4 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_9 :
    m8b_22b_evBoxOk 4 ⟨657, 659, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_10 :
    m8b_22b_evBoxOk 4 ⟨659, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_11 :
    m8b_22b_evBoxOk 4 ⟨661, 663, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_12 :
    m8b_22b_evBoxOk 4 ⟨663, 665, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_13 :
    m8b_22b_evBoxOk 4 ⟨665, 667, 128, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_14 :
    m8b_22b_evBoxOk 4 ⟨667, 669, 128, 22, 8, 2⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_15 :
    m8b_22b_evBoxOk 4 ⟨669, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_16 :
    m8b_22b_evBoxOk 4 ⟨671, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_17 :
    m8b_22b_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_18 :
    m8b_22b_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_19 :
    m8b_22b_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_20 :
    m8b_22b_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_21 :
    m8b_22b_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_22 :
    m8b_22b_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_23 :
    m8b_22b_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_24 :
    m8b_22b_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_25 :
    m8b_22b_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_26 :
    m8b_22b_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_27 :
    m8b_22b_evBoxOk 4 ⟨693, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_28 :
    m8b_22b_evBoxOk 4 ⟨697, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_29 :
    m8b_22b_evBoxOk 4 ⟨701, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_30 :
    m8b_22b_evBoxOk 4 ⟨705, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_31 :
    m8b_22b_evBoxOk 4 ⟨709, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_32 :
    m8b_22b_evBoxOk 4 ⟨713, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_33 :
    m8b_22b_evBoxOk 4 ⟨717, 721, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_34 :
    m8b_22b_evBoxOk 4 ⟨721, 725, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_35 :
    m8b_22b_evBoxOk 4 ⟨725, 729, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_36 :
    m8b_22b_evBoxOk 4 ⟨729, 733, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_37 :
    m8b_22b_evBoxOk 4 ⟨733, 737, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_38 :
    m8b_22b_evBoxOk 4 ⟨737, 741, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_39 :
    m8b_22b_evBoxOk 4 ⟨741, 745, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_40 :
    m8b_22b_evBoxOk 4 ⟨745, 749, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_41 :
    m8b_22b_evBoxOk 4 ⟨749, 753, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_42 :
    m8b_22b_evBoxOk 4 ⟨753, 757, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_43 :
    m8b_22b_evBoxOk 4 ⟨757, 761, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_44 :
    m8b_22b_evBoxOk 4 ⟨761, 765, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_45 :
    m8b_22b_evBoxOk 4 ⟨765, 769, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_46 :
    m8b_22b_evBoxOk 4 ⟨769, 773, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_47 :
    m8b_22b_evBoxOk 4 ⟨773, 777, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_48 :
    m8b_22b_evBoxOk 4 ⟨777, 781, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_49 :
    m8b_22b_evBoxOk 4 ⟨781, 785, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_50 :
    m8b_22b_evBoxOk 4 ⟨785, 789, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_51 :
    m8b_22b_evBoxOk 4 ⟨789, 793, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_52 :
    m8b_22b_evBoxOk 4 ⟨793, 797, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_53 :
    m8b_22b_evBoxOk 4 ⟨797, 801, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_54 :
    m8b_22b_evBoxOk 4 ⟨801, 805, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_55 :
    m8b_22b_evBoxOk 4 ⟨805, 809, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_56 :
    m8b_22b_evBoxOk 4 ⟨809, 813, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_57 :
    m8b_22b_evBoxOk 4 ⟨813, 817, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_58 :
    m8b_22b_evBoxOk 4 ⟨817, 821, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_59 :
    m8b_22b_evBoxOk 4 ⟨821, 825, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_60 :
    m8b_22b_evBoxOk 4 ⟨825, 829, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_61 :
    m8b_22b_evBoxOk 4 ⟨829, 833, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_62 :
    m8b_22b_evBoxOk 4 ⟨833, 837, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_63 :
    m8b_22b_evBoxOk 4 ⟨837, 841, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_64 :
    m8b_22b_evBoxOk 4 ⟨841, 845, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_65 :
    m8b_22b_evBoxOk 4 ⟨845, 849, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_66 :
    m8b_22b_evBoxOk 4 ⟨849, 853, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_67 :
    m8b_22b_evBoxOk 4 ⟨853, 857, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_68 :
    m8b_22b_evBoxOk 4 ⟨857, 861, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_69 :
    m8b_22b_evBoxOk 4 ⟨861, 865, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_70 :
    m8b_22b_evBoxOk 4 ⟨865, 869, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_71 :
    m8b_22b_evBoxOk 4 ⟨869, 873, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_72 :
    m8b_22b_evBoxOk 4 ⟨873, 877, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_73 :
    m8b_22b_evBoxOk 4 ⟨877, 881, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_74 :
    m8b_22b_evBoxOk 4 ⟨881, 885, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_75 :
    m8b_22b_evBoxOk 4 ⟨885, 889, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_76 :
    m8b_22b_evBoxOk 4 ⟨889, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_77 :
    m8b_22b_evBoxOk 4 ⟨893, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_78 :
    m8b_22b_evBoxOk 4 ⟨897, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_79 :
    m8b_22b_evBoxOk 4 ⟨901, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_80 :
    m8b_22b_evBoxOk 4 ⟨905, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_81 :
    m8b_22b_evBoxOk 4 ⟨909, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_82 :
    m8b_22b_evBoxOk 4 ⟨913, 917, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_83 :
    m8b_22b_evBoxOk 4 ⟨917, 921, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_84 :
    m8b_22b_evBoxOk 4 ⟨921, 925, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_85 :
    m8b_22b_evBoxOk 4 ⟨925, 927, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_86 :
    m8b_22b_evBoxOk 4 ⟨927, 929, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_87 :
    m8b_22b_evBoxOk 4 ⟨929, 931, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_88 :
    m8b_22b_evBoxOk 4 ⟨931, 933, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_89 :
    m8b_22b_evBoxOk 4 ⟨933, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_90 :
    m8b_22b_evBoxOk 4 ⟨935, 937, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_91 :
    m8b_22b_evBoxOk 4 ⟨937, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_92 :
    m8b_22b_evBoxOk 4 ⟨939, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_93 :
    m8b_22b_evBoxOk 4 ⟨941, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_94 :
    m8b_22b_evBoxOk 4 ⟨943, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_95 :
    m8b_22b_evBoxOk 4 ⟨945, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_96 :
    m8b_22b_evBoxOk 4 ⟨947, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_97 :
    m8b_22b_evBoxOk 4 ⟨949, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_98 :
    m8b_22b_evBoxOk 4 ⟨951, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_99 :
    m8b_22b_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_100 :
    m8b_22b_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_101 :
    m8b_22b_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_102 :
    m8b_22b_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_103 :
    m8b_22b_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_104 :
    m8b_22b_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_105 :
    m8b_22b_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_106 :
    m8b_22b_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_107 :
    m8b_22b_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_108 :
    m8b_22b_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_109 :
    m8b_22b_evBoxOk 4 ⟨973, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_110 :
    m8b_22b_evBoxOk 4 ⟨975, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_111 :
    m8b_22b_evBoxOk 4 ⟨977, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_112 :
    m8b_22b_evBoxOk 4 ⟨979, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_113 :
    m8b_22b_evBoxOk 4 ⟨981, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_114 :
    m8b_22b_evBoxOk 4 ⟨983, 985, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_115 :
    m8b_22b_evBoxOk 4 ⟨985, 987, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_116 :
    m8b_22b_evBoxOk 4 ⟨987, 989, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_117 :
    m8b_22b_evBoxOk 4 ⟨989, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_118 :
    m8b_22b_evBoxOk 4 ⟨991, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_119 :
    m8b_22b_evBoxOk 4 ⟨993, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_120 :
    m8b_22b_evBoxOk 4 ⟨995, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_121 :
    m8b_22b_evBoxOk 4 ⟨997, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_122 :
    m8b_22b_evBoxOk 4 ⟨999, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_123 :
    m8b_22b_evBoxOk 4 ⟨1001, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_124 :
    m8b_22b_evBoxOk 4 ⟨1003, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_125 :
    m8b_22b_evBoxOk 4 ⟨1005, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_126 :
    m8b_22b_evBoxOk 4 ⟨1007, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_127 :
    m8b_22b_evBoxOk 4 ⟨1009, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_128 :
    m8b_22b_evBoxOk 4 ⟨1011, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_129 :
    m8b_22b_evBoxOk 4 ⟨1013, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_130 :
    m8b_22b_evBoxOk 4 ⟨1015, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_131 :
    m8b_22b_evBoxOk 4 ⟨1017, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_132 :
    m8b_22b_evBoxOk 4 ⟨1019, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_133 :
    m8b_22b_evBoxOk 4 ⟨1021, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_134 :
    m8b_22b_evBoxOk 4 ⟨1023, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_135 :
    m8b_22b_evBoxOk 4 ⟨1025, 1027, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_136 :
    m8b_22b_evBoxOk 4 ⟨1027, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_137 :
    m8b_22b_evBoxOk 4 ⟨1029, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_138 :
    m8b_22b_evBoxOk 4 ⟨1031, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_139 :
    m8b_22b_evBoxOk 4 ⟨1033, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_140 :
    m8b_22b_evBoxOk 4 ⟨1035, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_141 :
    m8b_22b_evBoxOk 4 ⟨1037, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_142 :
    m8b_22b_evBoxOk 4 ⟨1039, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_143 :
    m8b_22b_evBoxOk 4 ⟨1041, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_144 :
    m8b_22b_evBoxOk 4 ⟨1043, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_145 :
    m8b_22b_evBoxOk 4 ⟨1045, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_146 :
    m8b_22b_evBoxOk 4 ⟨1047, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_147 :
    m8b_22b_evBoxOk 4 ⟨1049, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_148 :
    m8b_22b_evBoxOk 4 ⟨1051, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_149 :
    m8b_22b_evBoxOk 4 ⟨1053, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_150 :
    m8b_22b_evBoxOk 4 ⟨1055, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_151 :
    m8b_22b_evBoxOk 4 ⟨1057, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_152 :
    m8b_22b_evBoxOk 4 ⟨1059, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_153 :
    m8b_22b_evBoxOk 4 ⟨1061, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_154 :
    m8b_22b_evBoxOk 4 ⟨1063, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_155 :
    m8b_22b_evBoxOk 4 ⟨1065, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_156 :
    m8b_22b_evBoxOk 4 ⟨1067, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_157 :
    m8b_22b_evBoxOk 4 ⟨1069, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_158 :
    m8b_22b_evBoxOk 4 ⟨1071, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_159 :
    m8b_22b_evBoxOk 4 ⟨1073, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_160 :
    m8b_22b_evBoxOk 4 ⟨1075, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_161 :
    m8b_22b_evBoxOk 4 ⟨1077, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_162 :
    m8b_22b_evBoxOk 4 ⟨1079, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_163 :
    m8b_22b_evBoxOk 4 ⟨1081, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_164 :
    m8b_22b_evBoxOk 4 ⟨1083, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_165 :
    m8b_22b_evBoxOk 4 ⟨1085, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_166 :
    m8b_22b_evBoxOk 4 ⟨1087, 1091, 128, 20, 7, 2⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_167 :
    m8b_22b_evBoxOk 4 ⟨1091, 1095, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_168 :
    m8b_22b_evBoxOk 4 ⟨1095, 1099, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_169 :
    m8b_22b_evBoxOk 4 ⟨1099, 1103, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_170 :
    m8b_22b_evBoxOk 4 ⟨1103, 1107, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_171 :
    m8b_22b_evBoxOk 4 ⟨1107, 1111, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_172 :
    m8b_22b_evBoxOk 4 ⟨1111, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_173 :
    m8b_22b_evBoxOk 4 ⟨1115, 1119, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_174 :
    m8b_22b_evBoxOk 4 ⟨1119, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_175 :
    m8b_22b_evBoxOk 4 ⟨1123, 1127, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_176 :
    m8b_22b_evBoxOk 4 ⟨1127, 1131, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_177 :
    m8b_22b_evBoxOk 4 ⟨1131, 1135, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_178 :
    m8b_22b_evBoxOk 4 ⟨1135, 1139, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_179 :
    m8b_22b_evBoxOk 4 ⟨1139, 1143, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_180 :
    m8b_22b_evBoxOk 4 ⟨1143, 1147, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_181 :
    m8b_22b_evBoxOk 4 ⟨1147, 1151, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_182 :
    m8b_22b_evBoxOk 4 ⟨1151, 1155, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_183 :
    m8b_22b_evBoxOk 4 ⟨1155, 1159, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_184 :
    m8b_22b_evBoxOk 4 ⟨1159, 1163, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_185 :
    m8b_22b_evBoxOk 4 ⟨1163, 1167, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_186 :
    m8b_22b_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_187 :
    m8b_22b_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_188 :
    m8b_22b_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_189 :
    m8b_22b_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_190 :
    m8b_22b_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_191 :
    m8b_22b_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_192 :
    m8b_22b_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_193 :
    m8b_22b_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_194 :
    m8b_22b_evBoxOk 4 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_195 :
    m8b_22b_evBoxOk 4 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_196 :
    m8b_22b_evBoxOk 4 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_197 :
    m8b_22b_evBoxOk 4 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_198 :
    m8b_22b_evBoxOk 4 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_199 :
    m8b_22b_evBoxOk 4 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_200 :
    m8b_22b_evBoxOk 4 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_201 :
    m8b_22b_evBoxOk 4 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_202 :
    m8b_22b_evBoxOk 4 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_203 :
    m8b_22b_evBoxOk 4 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_204 :
    m8b_22b_evBoxOk 4 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_205 :
    m8b_22b_evBoxOk 4 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_206 :
    m8b_22b_evBoxOk 4 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_207 :
    m8b_22b_evBoxOk 4 ⟨1251, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_208 :
    m8b_22b_evBoxOk 4 ⟨1255, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_209 :
    m8b_22b_evBoxOk 4 ⟨1259, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_210 :
    m8b_22b_evBoxOk 4 ⟨1263, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_211 :
    m8b_22b_evBoxOk 4 ⟨1267, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_212 :
    m8b_22b_evBoxOk 4 ⟨1271, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_213 :
    m8b_22b_evBoxOk 4 ⟨1275, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_214 :
    m8b_22b_evBoxOk 4 ⟨1279, 1283, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_215 :
    m8b_22b_evBoxOk 4 ⟨1283, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_216 :
    m8b_22b_evBoxOk 4 ⟨1287, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_217 :
    m8b_22b_evBoxOk 4 ⟨1291, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_218 :
    m8b_22b_evBoxOk 4 ⟨1295, 1299, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_219 :
    m8b_22b_evBoxOk 4 ⟨1299, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_220 :
    m8b_22b_evBoxOk 4 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_221 :
    m8b_22b_evBoxOk 4 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_222 :
    m8b_22b_evBoxOk 4 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_223 :
    m8b_22b_evBoxOk 4 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_224 :
    m8b_22b_evBoxOk 4 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_225 :
    m8b_22b_evBoxOk 4 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_226 :
    m8b_22b_evBoxOk 4 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_227 :
    m8b_22b_evBoxOk 4 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_228 :
    m8b_22b_evBoxOk 4 ⟨1335, 1343, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_229 :
    m8b_22b_evBoxOk 4 ⟨1343, 1351, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_230 :
    m8b_22b_evBoxOk 4 ⟨1351, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_231 :
    m8b_22b_evBoxOk 4 ⟨1359, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_232 :
    m8b_22b_evBoxOk 4 ⟨1367, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_233 :
    m8b_22b_evBoxOk 4 ⟨1375, 1383, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_234 :
    m8b_22b_evBoxOk 4 ⟨1383, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_235 :
    m8b_22b_evBoxOk 4 ⟨1391, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_236 :
    m8b_22b_evBoxOk 4 ⟨1399, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_237 :
    m8b_22b_evBoxOk 4 ⟨1407, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_238 :
    m8b_22b_evBoxOk 4 ⟨1415, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_239 :
    m8b_22b_evBoxOk 4 ⟨1423, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_240 :
    m8b_22b_evBoxOk 4 ⟨1431, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_241 :
    m8b_22b_evBoxOk 4 ⟨1439, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_242 :
    m8b_22b_evBoxOk 4 ⟨1447, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_243 :
    m8b_22b_evBoxOk 4 ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_244 :
    m8b_22b_evBoxOk 4 ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_245 :
    m8b_22b_evBoxOk 4 ⟨1471, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_246 :
    m8b_22b_evBoxOk 4 ⟨1479, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_247 :
    m8b_22b_evBoxOk 4 ⟨1487, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_248 :
    m8b_22b_evBoxOk 4 ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_249 :
    m8b_22b_evBoxOk 4 ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_250 :
    m8b_22b_evBoxOk 4 ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_251 :
    m8b_22b_evBoxOk 4 ⟨1519, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_252 :
    m8b_22b_evBoxOk 4 ⟨1527, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_253 :
    m8b_22b_evBoxOk 4 ⟨1535, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_254 :
    m8b_22b_evBoxOk 4 ⟨1543, 1559, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_255 :
    m8b_22b_evBoxOk 4 ⟨1559, 1575, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_256 :
    m8b_22b_evBoxOk 4 ⟨1575, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_257 :
    m8b_22b_evBoxOk 4 ⟨1591, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_258 :
    m8b_22b_evBoxOk 4 ⟨1607, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_259 :
    m8b_22b_evBoxOk 4 ⟨1623, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_260 :
    m8b_22b_evBoxOk 4 ⟨1639, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_261 :
    m8b_22b_evBoxOk 4 ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_262 :
    m8b_22b_evBoxOk 4 ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_263 :
    m8b_22b_evBoxOk 4 ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_264 :
    m8b_22b_evBoxOk 4 ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_265 :
    m8b_22b_evBoxOk 4 ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_266 :
    m8b_22b_evBoxOk 4 ⟨1735, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_267 :
    m8b_22b_evBoxOk 4 ⟨1751, 1767, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_268 :
    m8b_22b_evBoxOk 4 ⟨1767, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_269 :
    m8b_22b_evBoxOk 4 ⟨1783, 1799, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_270 :
    m8b_22b_evBoxOk 4 ⟨1799, 1815, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_271 :
    m8b_22b_evBoxOk 4 ⟨1815, 1831, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_272 :
    m8b_22b_evBoxOk 4 ⟨1831, 1847, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_273 :
    m8b_22b_evBoxOk 4 ⟨1847, 1863, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_274 :
    m8b_22b_evBoxOk 4 ⟨1863, 1879, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_275 :
    m8b_22b_evBoxOk 4 ⟨1879, 1895, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_276 :
    m8b_22b_evBoxOk 4 ⟨1895, 1927, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_277 :
    m8b_22b_evBoxOk 4 ⟨1927, 1959, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_278 :
    m8b_22b_evBoxOk 4 ⟨1959, 1991, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_279 :
    m8b_22b_evBoxOk 4 ⟨1991, 2023, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_280 :
    m8b_22b_evBoxOk 4 ⟨2023, 2055, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_281 :
    m8b_22b_evBoxOk 4 ⟨2055, 2087, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_282 :
    m8b_22b_evBoxOk 4 ⟨2087, 2119, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_283 :
    m8b_22b_evBoxOk 4 ⟨2119, 2151, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_284 :
    m8b_22b_evBoxOk 4 ⟨2151, 2183, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_285 :
    m8b_22b_evBoxOk 4 ⟨2183, 2215, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_286 :
    m8b_22b_evBoxOk 4 ⟨2215, 2247, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_287 :
    m8b_22b_evBoxOk 4 ⟨2247, 2279, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_288 :
    m8b_22b_evBoxOk 4 ⟨2279, 2311, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_289 :
    m8b_22b_evBoxOk 4 ⟨2311, 2343, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_290 :
    m8b_22b_evBoxOk 4 ⟨2343, 2375, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_291 :
    m8b_22b_evBoxOk 4 ⟨2375, 2407, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_292 :
    m8b_22b_evBoxOk 4 ⟨2407, 2439, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_293 :
    m8b_22b_evBoxOk 4 ⟨2439, 2471, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_294 :
    m8b_22b_evBoxOk 4 ⟨2471, 2503, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_295 :
    m8b_22b_evBoxOk 4 ⟨2503, 2535, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_296 :
    m8b_22b_evBoxOk 4 ⟨2535, 2567, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_297 :
    m8b_22b_evBoxOk 4 ⟨2567, 2631, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_298 :
    m8b_22b_evBoxOk 4 ⟨2631, 2695, 128, 14, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_299 :
    m8b_22b_evBoxOk 4 ⟨2695, 2759, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_300 :
    m8b_22b_evBoxOk 4 ⟨2759, 2823, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_301 :
    m8b_22b_evBoxOk 4 ⟨2823, 2887, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_302 :
    m8b_22b_evBoxOk 4 ⟨2887, 2951, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_303 :
    m8b_22b_evBoxOk 4 ⟨2951, 3015, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_304 :
    m8b_22b_evBoxOk 4 ⟨3015, 3079, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_305 :
    m8b_22b_evBoxOk 4 ⟨3079, 3143, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_306 :
    m8b_22b_evBoxOk 4 ⟨3143, 3207, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_307 :
    m8b_22b_evBoxOk 4 ⟨3207, 3271, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_308 :
    m8b_22b_evBoxOk 4 ⟨3271, 3335, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_309 :
    m8b_22b_evBoxOk 4 ⟨3335, 3399, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_310 :
    m8b_22b_evBoxOk 4 ⟨3399, 3463, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_311 :
    m8b_22b_evBoxOk 4 ⟨3463, 3527, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_312 :
    m8b_22b_evBoxOk 4 ⟨3527, 3591, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_313 :
    m8b_22b_evBoxOk 4 ⟨3591, 3655, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_314 :
    m8b_22b_evBoxOk 4 ⟨3655, 3719, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_315 :
    m8b_22b_evBoxOk 4 ⟨3719, 3783, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_316 :
    m8b_22b_evBoxOk 4 ⟨3783, 3847, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_317 :
    m8b_22b_evBoxOk 4 ⟨3847, 3911, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_318 :
    m8b_22b_evBoxOk 4 ⟨3911, 4039, 128, 9, 4, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_319 :
    m8b_22b_evBoxOk 4 ⟨4039, 4167, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_320 :
    m8b_22b_evBoxOk 4 ⟨4167, 4295, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_321 :
    m8b_22b_evBoxOk 4 ⟨4295, 4423, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_322 :
    m8b_22b_evBoxOk 4 ⟨4423, 4551, 128, 7, 3, 1⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_323 :
    m8b_22b_evBoxOk 4 ⟨4551, 4679, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_324 :
    m8b_22b_evBoxOk 4 ⟨4679, 4807, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_325 :
    m8b_22b_evBoxOk 4 ⟨4807, 4935, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_326 :
    m8b_22b_evBoxOk 4 ⟨4935, 5063, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_327 :
    m8b_22b_evBoxOk 4 ⟨5063, 5191, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_328 :
    m8b_22b_evBoxOk 4 ⟨5191, 5319, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_329 :
    m8b_22b_evBoxOk 4 ⟨5319, 5447, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_330 :
    m8b_22b_evBoxOk 4 ⟨5447, 5575, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_331 :
    m8b_22b_evBoxOk 4 ⟨5575, 5703, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_332 :
    m8b_22b_evBoxOk 4 ⟨5703, 5831, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_333 :
    m8b_22b_evBoxOk 4 ⟨5831, 5959, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_334 :
    m8b_22b_evBoxOk 4 ⟨5959, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8b_22b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      825 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      5 1 (m8b_22b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_59 <|
  hr
private theorem m8b_22b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      995 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      825 128 (m8b_22b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_119 <|
  hr
private theorem m8b_22b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      1143 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      995 128 (m8b_22b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_179 <|
  hr
private theorem m8b_22b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      1431 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      1143 128 (m8b_22b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_239 <|
  hr
private theorem m8b_22b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      2759 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      1431 128 (m8b_22b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_299 <|
  hr
private theorem m8b_22b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      2759 128 m8b_22b_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8b_22b_ev4_334 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8b_22b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_22b_m11 m8b_22b_m12 m8b_22b_m22
      m8b_22b_m11Col m8b_22b_m12Col m8b_22b_m22Col
      m8b_22b_hsI m8b_22b_hσI m8b_22b_heI
      4 48 1
      5 1 m8b_22b_ev4_boxes = true :=
  m8b_22b_ev4_ok_s0 <|
  m8b_22b_ev4_ok_s1 <|
  m8b_22b_ev4_ok_s2 <|
  m8b_22b_ev4_ok_s3 <|
  m8b_22b_ev4_ok_s4 <|
  m8b_22b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
