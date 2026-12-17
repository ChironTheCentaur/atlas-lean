/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B00aaCore

/-!
# Mixed Even Chunk 2 for `[0.517,0.5184]x[1.26,1.2615]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b3b_00aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_00aa_ev4_0 :
    b3b_00aa_evBoxOk 4 ⟨640, 641, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_1 :
    b3b_00aa_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_2 :
    b3b_00aa_evBoxOk 4 ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_3 :
    b3b_00aa_evBoxOk 4 ⟨647, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_4 :
    b3b_00aa_evBoxOk 4 ⟨651, 655, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_5 :
    b3b_00aa_evBoxOk 4 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_6 :
    b3b_00aa_evBoxOk 4 ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_7 :
    b3b_00aa_evBoxOk 4 ⟨659, 661, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_8 :
    b3b_00aa_evBoxOk 4 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_9 :
    b3b_00aa_evBoxOk 4 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_10 :
    b3b_00aa_evBoxOk 4 ⟨665, 667, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_11 :
    b3b_00aa_evBoxOk 4 ⟨667, 669, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_12 :
    b3b_00aa_evBoxOk 4 ⟨669, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_13 :
    b3b_00aa_evBoxOk 4 ⟨671, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_14 :
    b3b_00aa_evBoxOk 4 ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_15 :
    b3b_00aa_evBoxOk 4 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_16 :
    b3b_00aa_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_17 :
    b3b_00aa_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_18 :
    b3b_00aa_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_19 :
    b3b_00aa_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_20 :
    b3b_00aa_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_21 :
    b3b_00aa_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_22 :
    b3b_00aa_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_23 :
    b3b_00aa_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_24 :
    b3b_00aa_evBoxOk 4 ⟨693, 697, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_25 :
    b3b_00aa_evBoxOk 4 ⟨697, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_26 :
    b3b_00aa_evBoxOk 4 ⟨701, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_27 :
    b3b_00aa_evBoxOk 4 ⟨705, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_28 :
    b3b_00aa_evBoxOk 4 ⟨709, 713, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_29 :
    b3b_00aa_evBoxOk 4 ⟨713, 717, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_30 :
    b3b_00aa_evBoxOk 4 ⟨717, 721, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_31 :
    b3b_00aa_evBoxOk 4 ⟨721, 725, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_32 :
    b3b_00aa_evBoxOk 4 ⟨725, 729, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_33 :
    b3b_00aa_evBoxOk 4 ⟨729, 733, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_34 :
    b3b_00aa_evBoxOk 4 ⟨733, 737, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_35 :
    b3b_00aa_evBoxOk 4 ⟨737, 741, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_36 :
    b3b_00aa_evBoxOk 4 ⟨741, 745, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_37 :
    b3b_00aa_evBoxOk 4 ⟨745, 749, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_38 :
    b3b_00aa_evBoxOk 4 ⟨749, 753, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_39 :
    b3b_00aa_evBoxOk 4 ⟨753, 757, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_40 :
    b3b_00aa_evBoxOk 4 ⟨757, 761, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_41 :
    b3b_00aa_evBoxOk 4 ⟨761, 765, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_42 :
    b3b_00aa_evBoxOk 4 ⟨765, 769, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_43 :
    b3b_00aa_evBoxOk 4 ⟨769, 773, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_44 :
    b3b_00aa_evBoxOk 4 ⟨773, 777, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_45 :
    b3b_00aa_evBoxOk 4 ⟨777, 781, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_46 :
    b3b_00aa_evBoxOk 4 ⟨781, 785, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_47 :
    b3b_00aa_evBoxOk 4 ⟨785, 789, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_48 :
    b3b_00aa_evBoxOk 4 ⟨789, 793, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_49 :
    b3b_00aa_evBoxOk 4 ⟨793, 797, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_50 :
    b3b_00aa_evBoxOk 4 ⟨797, 801, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_51 :
    b3b_00aa_evBoxOk 4 ⟨801, 805, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_52 :
    b3b_00aa_evBoxOk 4 ⟨805, 809, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_53 :
    b3b_00aa_evBoxOk 4 ⟨809, 813, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_54 :
    b3b_00aa_evBoxOk 4 ⟨813, 817, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_55 :
    b3b_00aa_evBoxOk 4 ⟨817, 821, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_56 :
    b3b_00aa_evBoxOk 4 ⟨821, 825, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_57 :
    b3b_00aa_evBoxOk 4 ⟨825, 829, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_58 :
    b3b_00aa_evBoxOk 4 ⟨829, 833, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_59 :
    b3b_00aa_evBoxOk 4 ⟨833, 837, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_60 :
    b3b_00aa_evBoxOk 4 ⟨837, 841, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_61 :
    b3b_00aa_evBoxOk 4 ⟨841, 845, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_62 :
    b3b_00aa_evBoxOk 4 ⟨845, 849, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_63 :
    b3b_00aa_evBoxOk 4 ⟨849, 853, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_64 :
    b3b_00aa_evBoxOk 4 ⟨853, 857, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_65 :
    b3b_00aa_evBoxOk 4 ⟨857, 861, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_66 :
    b3b_00aa_evBoxOk 4 ⟨861, 865, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_67 :
    b3b_00aa_evBoxOk 4 ⟨865, 869, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_68 :
    b3b_00aa_evBoxOk 4 ⟨869, 873, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_69 :
    b3b_00aa_evBoxOk 4 ⟨873, 877, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_70 :
    b3b_00aa_evBoxOk 4 ⟨877, 881, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_71 :
    b3b_00aa_evBoxOk 4 ⟨881, 885, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_72 :
    b3b_00aa_evBoxOk 4 ⟨885, 889, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_73 :
    b3b_00aa_evBoxOk 4 ⟨889, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_74 :
    b3b_00aa_evBoxOk 4 ⟨893, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_75 :
    b3b_00aa_evBoxOk 4 ⟨897, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_76 :
    b3b_00aa_evBoxOk 4 ⟨901, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_77 :
    b3b_00aa_evBoxOk 4 ⟨905, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_78 :
    b3b_00aa_evBoxOk 4 ⟨909, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_79 :
    b3b_00aa_evBoxOk 4 ⟨913, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_80 :
    b3b_00aa_evBoxOk 4 ⟨917, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_81 :
    b3b_00aa_evBoxOk 4 ⟨921, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_82 :
    b3b_00aa_evBoxOk 4 ⟨925, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_83 :
    b3b_00aa_evBoxOk 4 ⟨929, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_84 :
    b3b_00aa_evBoxOk 4 ⟨933, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_85 :
    b3b_00aa_evBoxOk 4 ⟨937, 941, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_86 :
    b3b_00aa_evBoxOk 4 ⟨941, 945, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_87 :
    b3b_00aa_evBoxOk 4 ⟨945, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_88 :
    b3b_00aa_evBoxOk 4 ⟨949, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_89 :
    b3b_00aa_evBoxOk 4 ⟨953, 957, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_90 :
    b3b_00aa_evBoxOk 4 ⟨957, 961, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_91 :
    b3b_00aa_evBoxOk 4 ⟨961, 965, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_92 :
    b3b_00aa_evBoxOk 4 ⟨965, 969, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_93 :
    b3b_00aa_evBoxOk 4 ⟨969, 973, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_94 :
    b3b_00aa_evBoxOk 4 ⟨973, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_95 :
    b3b_00aa_evBoxOk 4 ⟨977, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_96 :
    b3b_00aa_evBoxOk 4 ⟨981, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_97 :
    b3b_00aa_evBoxOk 4 ⟨985, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_98 :
    b3b_00aa_evBoxOk 4 ⟨989, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_99 :
    b3b_00aa_evBoxOk 4 ⟨993, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_100 :
    b3b_00aa_evBoxOk 4 ⟨997, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_101 :
    b3b_00aa_evBoxOk 4 ⟨1001, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_102 :
    b3b_00aa_evBoxOk 4 ⟨1005, 1009, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_103 :
    b3b_00aa_evBoxOk 4 ⟨1009, 1013, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_104 :
    b3b_00aa_evBoxOk 4 ⟨1013, 1017, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_105 :
    b3b_00aa_evBoxOk 4 ⟨1017, 1021, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_106 :
    b3b_00aa_evBoxOk 4 ⟨1021, 1025, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_107 :
    b3b_00aa_evBoxOk 4 ⟨1025, 1029, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_108 :
    b3b_00aa_evBoxOk 4 ⟨1029, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_109 :
    b3b_00aa_evBoxOk 4 ⟨1033, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_110 :
    b3b_00aa_evBoxOk 4 ⟨1037, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_111 :
    b3b_00aa_evBoxOk 4 ⟨1041, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_112 :
    b3b_00aa_evBoxOk 4 ⟨1045, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_113 :
    b3b_00aa_evBoxOk 4 ⟨1049, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_114 :
    b3b_00aa_evBoxOk 4 ⟨1053, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_115 :
    b3b_00aa_evBoxOk 4 ⟨1057, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_116 :
    b3b_00aa_evBoxOk 4 ⟨1061, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_117 :
    b3b_00aa_evBoxOk 4 ⟨1065, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_118 :
    b3b_00aa_evBoxOk 4 ⟨1069, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_119 :
    b3b_00aa_evBoxOk 4 ⟨1073, 1081, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_120 :
    b3b_00aa_evBoxOk 4 ⟨1081, 1089, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_121 :
    b3b_00aa_evBoxOk 4 ⟨1089, 1097, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_122 :
    b3b_00aa_evBoxOk 4 ⟨1097, 1105, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_123 :
    b3b_00aa_evBoxOk 4 ⟨1105, 1113, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_124 :
    b3b_00aa_evBoxOk 4 ⟨1113, 1121, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_125 :
    b3b_00aa_evBoxOk 4 ⟨1121, 1129, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_126 :
    b3b_00aa_evBoxOk 4 ⟨1129, 1137, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_127 :
    b3b_00aa_evBoxOk 4 ⟨1137, 1145, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_128 :
    b3b_00aa_evBoxOk 4 ⟨1145, 1153, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_129 :
    b3b_00aa_evBoxOk 4 ⟨1153, 1161, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_130 :
    b3b_00aa_evBoxOk 4 ⟨1161, 1169, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_131 :
    b3b_00aa_evBoxOk 4 ⟨1169, 1177, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_132 :
    b3b_00aa_evBoxOk 4 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_133 :
    b3b_00aa_evBoxOk 4 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_134 :
    b3b_00aa_evBoxOk 4 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_135 :
    b3b_00aa_evBoxOk 4 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_136 :
    b3b_00aa_evBoxOk 4 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_137 :
    b3b_00aa_evBoxOk 4 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_138 :
    b3b_00aa_evBoxOk 4 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_139 :
    b3b_00aa_evBoxOk 4 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_140 :
    b3b_00aa_evBoxOk 4 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_141 :
    b3b_00aa_evBoxOk 4 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_142 :
    b3b_00aa_evBoxOk 4 ⟨1217, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_143 :
    b3b_00aa_evBoxOk 4 ⟨1221, 1229, 128, 20, 8, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_144 :
    b3b_00aa_evBoxOk 4 ⟨1229, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_145 :
    b3b_00aa_evBoxOk 4 ⟨1237, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_146 :
    b3b_00aa_evBoxOk 4 ⟨1245, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_147 :
    b3b_00aa_evBoxOk 4 ⟨1253, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_148 :
    b3b_00aa_evBoxOk 4 ⟨1261, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_149 :
    b3b_00aa_evBoxOk 4 ⟨1269, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_150 :
    b3b_00aa_evBoxOk 4 ⟨1277, 1285, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_151 :
    b3b_00aa_evBoxOk 4 ⟨1285, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_152 :
    b3b_00aa_evBoxOk 4 ⟨1293, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_153 :
    b3b_00aa_evBoxOk 4 ⟨1301, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_154 :
    b3b_00aa_evBoxOk 4 ⟨1309, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_155 :
    b3b_00aa_evBoxOk 4 ⟨1317, 1325, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_156 :
    b3b_00aa_evBoxOk 4 ⟨1325, 1333, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_157 :
    b3b_00aa_evBoxOk 4 ⟨1333, 1341, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_158 :
    b3b_00aa_evBoxOk 4 ⟨1341, 1349, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_159 :
    b3b_00aa_evBoxOk 4 ⟨1349, 1357, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_160 :
    b3b_00aa_evBoxOk 4 ⟨1357, 1365, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_161 :
    b3b_00aa_evBoxOk 4 ⟨1365, 1373, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_162 :
    b3b_00aa_evBoxOk 4 ⟨1373, 1381, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_163 :
    b3b_00aa_evBoxOk 4 ⟨1381, 1389, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_164 :
    b3b_00aa_evBoxOk 4 ⟨1389, 1397, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_165 :
    b3b_00aa_evBoxOk 4 ⟨1397, 1405, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_166 :
    b3b_00aa_evBoxOk 4 ⟨1405, 1413, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_167 :
    b3b_00aa_evBoxOk 4 ⟨1413, 1429, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_168 :
    b3b_00aa_evBoxOk 4 ⟨1429, 1445, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_169 :
    b3b_00aa_evBoxOk 4 ⟨1445, 1461, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_170 :
    b3b_00aa_evBoxOk 4 ⟨1461, 1477, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_171 :
    b3b_00aa_evBoxOk 4 ⟨1477, 1493, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_172 :
    b3b_00aa_evBoxOk 4 ⟨1493, 1509, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_173 :
    b3b_00aa_evBoxOk 4 ⟨1509, 1525, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_174 :
    b3b_00aa_evBoxOk 4 ⟨1525, 1541, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_175 :
    b3b_00aa_evBoxOk 4 ⟨1541, 1557, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_176 :
    b3b_00aa_evBoxOk 4 ⟨1557, 1573, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_177 :
    b3b_00aa_evBoxOk 4 ⟨1573, 1589, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_178 :
    b3b_00aa_evBoxOk 4 ⟨1589, 1605, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_179 :
    b3b_00aa_evBoxOk 4 ⟨1605, 1621, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_180 :
    b3b_00aa_evBoxOk 4 ⟨1621, 1637, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_181 :
    b3b_00aa_evBoxOk 4 ⟨1637, 1653, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_182 :
    b3b_00aa_evBoxOk 4 ⟨1653, 1669, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_183 :
    b3b_00aa_evBoxOk 4 ⟨1669, 1701, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_184 :
    b3b_00aa_evBoxOk 4 ⟨1701, 1733, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_185 :
    b3b_00aa_evBoxOk 4 ⟨1733, 1765, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_186 :
    b3b_00aa_evBoxOk 4 ⟨1765, 1797, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_187 :
    b3b_00aa_evBoxOk 4 ⟨1797, 1829, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_188 :
    b3b_00aa_evBoxOk 4 ⟨1829, 1861, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_189 :
    b3b_00aa_evBoxOk 4 ⟨1861, 1893, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_190 :
    b3b_00aa_evBoxOk 4 ⟨1893, 1925, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_191 :
    b3b_00aa_evBoxOk 4 ⟨1925, 1957, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_192 :
    b3b_00aa_evBoxOk 4 ⟨1957, 1989, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_193 :
    b3b_00aa_evBoxOk 4 ⟨1989, 2021, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_194 :
    b3b_00aa_evBoxOk 4 ⟨2021, 2053, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_195 :
    b3b_00aa_evBoxOk 4 ⟨2053, 2085, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_196 :
    b3b_00aa_evBoxOk 4 ⟨2085, 2117, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_197 :
    b3b_00aa_evBoxOk 4 ⟨2117, 2149, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_198 :
    b3b_00aa_evBoxOk 4 ⟨2149, 2181, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_199 :
    b3b_00aa_evBoxOk 4 ⟨2181, 2213, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_200 :
    b3b_00aa_evBoxOk 4 ⟨2213, 2277, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_201 :
    b3b_00aa_evBoxOk 4 ⟨2277, 2341, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_202 :
    b3b_00aa_evBoxOk 4 ⟨2341, 2405, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_203 :
    b3b_00aa_evBoxOk 4 ⟨2405, 2469, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_204 :
    b3b_00aa_evBoxOk 4 ⟨2469, 2533, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_205 :
    b3b_00aa_evBoxOk 4 ⟨2533, 2597, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_206 :
    b3b_00aa_evBoxOk 4 ⟨2597, 2661, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_207 :
    b3b_00aa_evBoxOk 4 ⟨2661, 2725, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_208 :
    b3b_00aa_evBoxOk 4 ⟨2725, 2789, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_209 :
    b3b_00aa_evBoxOk 4 ⟨2789, 2853, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_210 :
    b3b_00aa_evBoxOk 4 ⟨2853, 2917, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_211 :
    b3b_00aa_evBoxOk 4 ⟨2917, 2981, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_212 :
    b3b_00aa_evBoxOk 4 ⟨2981, 3045, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_213 :
    b3b_00aa_evBoxOk 4 ⟨3045, 3109, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_214 :
    b3b_00aa_evBoxOk 4 ⟨3109, 3173, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_215 :
    b3b_00aa_evBoxOk 4 ⟨3173, 3237, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_216 :
    b3b_00aa_evBoxOk 4 ⟨3237, 3301, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_217 :
    b3b_00aa_evBoxOk 4 ⟨3301, 3365, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_218 :
    b3b_00aa_evBoxOk 4 ⟨3365, 3493, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_219 :
    b3b_00aa_evBoxOk 4 ⟨3493, 3621, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_220 :
    b3b_00aa_evBoxOk 4 ⟨3621, 3749, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_221 :
    b3b_00aa_evBoxOk 4 ⟨3749, 3877, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_222 :
    b3b_00aa_evBoxOk 4 ⟨3877, 4005, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_223 :
    b3b_00aa_evBoxOk 4 ⟨4005, 4133, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_224 :
    b3b_00aa_evBoxOk 4 ⟨4133, 4261, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_225 :
    b3b_00aa_evBoxOk 4 ⟨4261, 4389, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_226 :
    b3b_00aa_evBoxOk 4 ⟨4389, 4517, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_227 :
    b3b_00aa_evBoxOk 4 ⟨4517, 4645, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_228 :
    b3b_00aa_evBoxOk 4 ⟨4645, 4773, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_229 :
    b3b_00aa_evBoxOk 4 ⟨4773, 4901, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_230 :
    b3b_00aa_evBoxOk 4 ⟨4901, 5029, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_231 :
    b3b_00aa_evBoxOk 4 ⟨5029, 5157, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_232 :
    b3b_00aa_evBoxOk 4 ⟨5157, 5285, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_233 :
    b3b_00aa_evBoxOk 4 ⟨5285, 5413, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_234 :
    b3b_00aa_evBoxOk 4 ⟨5413, 5541, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_235 :
    b3b_00aa_evBoxOk 4 ⟨5541, 5669, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_236 :
    b3b_00aa_evBoxOk 4 ⟨5669, 5797, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_237 :
    b3b_00aa_evBoxOk 4 ⟨5797, 6053, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_238 :
    b3b_00aa_evBoxOk 4 ⟨6053, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_00aa_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      837 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      5 1 (b3b_00aa_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_59 <|
  hr
private theorem b3b_00aa_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      1081 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      837 128 (b3b_00aa_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_119 <|
  hr
private theorem b3b_00aa_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      1621 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      1081 128 (b3b_00aa_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_179 <|
  hr
private theorem b3b_00aa_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      1621 128 b3b_00aa_ev4_boxes_c3 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_00aa_ev4_238 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3b_00aa_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_00aa_m11 b3b_00aa_m12 b3b_00aa_m22
      b3b_00aa_m11Col b3b_00aa_m12Col b3b_00aa_m22Col
      b3b_00aa_hsI b3b_00aa_hσI b3b_00aa_heI
      4 48 1
      5 1 b3b_00aa_ev4_boxes = true :=
  b3b_00aa_ev4_ok_s0 <|
  b3b_00aa_ev4_ok_s1 <|
  b3b_00aa_ev4_ok_s2 <|
  b3b_00aa_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
