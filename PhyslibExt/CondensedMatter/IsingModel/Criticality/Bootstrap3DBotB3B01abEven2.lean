/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B01abCore

/-!
# Mixed Even Chunk 2 for `[0.517,0.5184]x[1.2675,1.269]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `b3b_01ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_01ab_ev4_0 :
    b3b_01ab_evBoxOk 4 ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_1 :
    b3b_01ab_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_2 :
    b3b_01ab_evBoxOk 4 ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_3 :
    b3b_01ab_evBoxOk 4 ⟨647, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_4 :
    b3b_01ab_evBoxOk 4 ⟨651, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_5 :
    b3b_01ab_evBoxOk 4 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_6 :
    b3b_01ab_evBoxOk 4 ⟨657, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_7 :
    b3b_01ab_evBoxOk 4 ⟨659, 661, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_8 :
    b3b_01ab_evBoxOk 4 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_9 :
    b3b_01ab_evBoxOk 4 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_10 :
    b3b_01ab_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_11 :
    b3b_01ab_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_12 :
    b3b_01ab_evBoxOk 4 ⟨669, 671, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_13 :
    b3b_01ab_evBoxOk 4 ⟨671, 673, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_14 :
    b3b_01ab_evBoxOk 4 ⟨673, 675, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_15 :
    b3b_01ab_evBoxOk 4 ⟨675, 677, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_16 :
    b3b_01ab_evBoxOk 4 ⟨677, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_17 :
    b3b_01ab_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_18 :
    b3b_01ab_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_19 :
    b3b_01ab_evBoxOk 4 ⟨683, 685, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_20 :
    b3b_01ab_evBoxOk 4 ⟨685, 687, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_21 :
    b3b_01ab_evBoxOk 4 ⟨687, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_22 :
    b3b_01ab_evBoxOk 4 ⟨689, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_23 :
    b3b_01ab_evBoxOk 4 ⟨691, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_24 :
    b3b_01ab_evBoxOk 4 ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_25 :
    b3b_01ab_evBoxOk 4 ⟨695, 699, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_26 :
    b3b_01ab_evBoxOk 4 ⟨699, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_27 :
    b3b_01ab_evBoxOk 4 ⟨703, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_28 :
    b3b_01ab_evBoxOk 4 ⟨707, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_29 :
    b3b_01ab_evBoxOk 4 ⟨711, 715, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_30 :
    b3b_01ab_evBoxOk 4 ⟨715, 719, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_31 :
    b3b_01ab_evBoxOk 4 ⟨719, 723, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_32 :
    b3b_01ab_evBoxOk 4 ⟨723, 727, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_33 :
    b3b_01ab_evBoxOk 4 ⟨727, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_34 :
    b3b_01ab_evBoxOk 4 ⟨731, 735, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_35 :
    b3b_01ab_evBoxOk 4 ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_36 :
    b3b_01ab_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_37 :
    b3b_01ab_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_38 :
    b3b_01ab_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_39 :
    b3b_01ab_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_40 :
    b3b_01ab_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_41 :
    b3b_01ab_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_42 :
    b3b_01ab_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_43 :
    b3b_01ab_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_44 :
    b3b_01ab_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_45 :
    b3b_01ab_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_46 :
    b3b_01ab_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_47 :
    b3b_01ab_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_48 :
    b3b_01ab_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_49 :
    b3b_01ab_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_50 :
    b3b_01ab_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_51 :
    b3b_01ab_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_52 :
    b3b_01ab_evBoxOk 4 ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_53 :
    b3b_01ab_evBoxOk 4 ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_54 :
    b3b_01ab_evBoxOk 4 ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_55 :
    b3b_01ab_evBoxOk 4 ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_56 :
    b3b_01ab_evBoxOk 4 ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_57 :
    b3b_01ab_evBoxOk 4 ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_58 :
    b3b_01ab_evBoxOk 4 ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_59 :
    b3b_01ab_evBoxOk 4 ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_60 :
    b3b_01ab_evBoxOk 4 ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_61 :
    b3b_01ab_evBoxOk 4 ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_62 :
    b3b_01ab_evBoxOk 4 ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_63 :
    b3b_01ab_evBoxOk 4 ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_64 :
    b3b_01ab_evBoxOk 4 ⟨851, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_65 :
    b3b_01ab_evBoxOk 4 ⟨855, 859, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_66 :
    b3b_01ab_evBoxOk 4 ⟨859, 863, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_67 :
    b3b_01ab_evBoxOk 4 ⟨863, 867, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_68 :
    b3b_01ab_evBoxOk 4 ⟨867, 871, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_69 :
    b3b_01ab_evBoxOk 4 ⟨871, 875, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_70 :
    b3b_01ab_evBoxOk 4 ⟨875, 879, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_71 :
    b3b_01ab_evBoxOk 4 ⟨879, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_72 :
    b3b_01ab_evBoxOk 4 ⟨883, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_73 :
    b3b_01ab_evBoxOk 4 ⟨887, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_74 :
    b3b_01ab_evBoxOk 4 ⟨891, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_75 :
    b3b_01ab_evBoxOk 4 ⟨895, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_76 :
    b3b_01ab_evBoxOk 4 ⟨899, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_77 :
    b3b_01ab_evBoxOk 4 ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_78 :
    b3b_01ab_evBoxOk 4 ⟨907, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_79 :
    b3b_01ab_evBoxOk 4 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_80 :
    b3b_01ab_evBoxOk 4 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_81 :
    b3b_01ab_evBoxOk 4 ⟨919, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_82 :
    b3b_01ab_evBoxOk 4 ⟨923, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_83 :
    b3b_01ab_evBoxOk 4 ⟨927, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_84 :
    b3b_01ab_evBoxOk 4 ⟨931, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_85 :
    b3b_01ab_evBoxOk 4 ⟨935, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_86 :
    b3b_01ab_evBoxOk 4 ⟨939, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_87 :
    b3b_01ab_evBoxOk 4 ⟨943, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_88 :
    b3b_01ab_evBoxOk 4 ⟨947, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_89 :
    b3b_01ab_evBoxOk 4 ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_90 :
    b3b_01ab_evBoxOk 4 ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_91 :
    b3b_01ab_evBoxOk 4 ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_92 :
    b3b_01ab_evBoxOk 4 ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_93 :
    b3b_01ab_evBoxOk 4 ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_94 :
    b3b_01ab_evBoxOk 4 ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_95 :
    b3b_01ab_evBoxOk 4 ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_96 :
    b3b_01ab_evBoxOk 4 ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_97 :
    b3b_01ab_evBoxOk 4 ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_98 :
    b3b_01ab_evBoxOk 4 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_99 :
    b3b_01ab_evBoxOk 4 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_100 :
    b3b_01ab_evBoxOk 4 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_101 :
    b3b_01ab_evBoxOk 4 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_102 :
    b3b_01ab_evBoxOk 4 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_103 :
    b3b_01ab_evBoxOk 4 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_104 :
    b3b_01ab_evBoxOk 4 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_105 :
    b3b_01ab_evBoxOk 4 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_106 :
    b3b_01ab_evBoxOk 4 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_107 :
    b3b_01ab_evBoxOk 4 ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_108 :
    b3b_01ab_evBoxOk 4 ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_109 :
    b3b_01ab_evBoxOk 4 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_110 :
    b3b_01ab_evBoxOk 4 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_111 :
    b3b_01ab_evBoxOk 4 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_112 :
    b3b_01ab_evBoxOk 4 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_113 :
    b3b_01ab_evBoxOk 4 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_114 :
    b3b_01ab_evBoxOk 4 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_115 :
    b3b_01ab_evBoxOk 4 ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_116 :
    b3b_01ab_evBoxOk 4 ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_117 :
    b3b_01ab_evBoxOk 4 ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_118 :
    b3b_01ab_evBoxOk 4 ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_119 :
    b3b_01ab_evBoxOk 4 ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_120 :
    b3b_01ab_evBoxOk 4 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_121 :
    b3b_01ab_evBoxOk 4 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_122 :
    b3b_01ab_evBoxOk 4 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_123 :
    b3b_01ab_evBoxOk 4 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_124 :
    b3b_01ab_evBoxOk 4 ⟨1091, 1099, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_125 :
    b3b_01ab_evBoxOk 4 ⟨1099, 1107, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_126 :
    b3b_01ab_evBoxOk 4 ⟨1107, 1115, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_127 :
    b3b_01ab_evBoxOk 4 ⟨1115, 1123, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_128 :
    b3b_01ab_evBoxOk 4 ⟨1123, 1131, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_129 :
    b3b_01ab_evBoxOk 4 ⟨1131, 1139, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_130 :
    b3b_01ab_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_131 :
    b3b_01ab_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_132 :
    b3b_01ab_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_133 :
    b3b_01ab_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_134 :
    b3b_01ab_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_135 :
    b3b_01ab_evBoxOk 4 ⟨1159, 1163, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_136 :
    b3b_01ab_evBoxOk 4 ⟨1163, 1167, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_137 :
    b3b_01ab_evBoxOk 4 ⟨1167, 1171, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_138 :
    b3b_01ab_evBoxOk 4 ⟨1171, 1175, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_139 :
    b3b_01ab_evBoxOk 4 ⟨1175, 1179, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_140 :
    b3b_01ab_evBoxOk 4 ⟨1179, 1183, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_141 :
    b3b_01ab_evBoxOk 4 ⟨1183, 1187, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_142 :
    b3b_01ab_evBoxOk 4 ⟨1187, 1191, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_143 :
    b3b_01ab_evBoxOk 4 ⟨1191, 1195, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_144 :
    b3b_01ab_evBoxOk 4 ⟨1195, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_145 :
    b3b_01ab_evBoxOk 4 ⟨1199, 1203, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_146 :
    b3b_01ab_evBoxOk 4 ⟨1203, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_147 :
    b3b_01ab_evBoxOk 4 ⟨1207, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_148 :
    b3b_01ab_evBoxOk 4 ⟨1211, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_149 :
    b3b_01ab_evBoxOk 4 ⟨1215, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_150 :
    b3b_01ab_evBoxOk 4 ⟨1219, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_151 :
    b3b_01ab_evBoxOk 4 ⟨1223, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_152 :
    b3b_01ab_evBoxOk 4 ⟨1227, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_153 :
    b3b_01ab_evBoxOk 4 ⟨1231, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_154 :
    b3b_01ab_evBoxOk 4 ⟨1235, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_155 :
    b3b_01ab_evBoxOk 4 ⟨1239, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_156 :
    b3b_01ab_evBoxOk 4 ⟨1243, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_157 :
    b3b_01ab_evBoxOk 4 ⟨1247, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_158 :
    b3b_01ab_evBoxOk 4 ⟨1251, 1255, 128, 20, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_159 :
    b3b_01ab_evBoxOk 4 ⟨1255, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_160 :
    b3b_01ab_evBoxOk 4 ⟨1263, 1271, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_161 :
    b3b_01ab_evBoxOk 4 ⟨1271, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_162 :
    b3b_01ab_evBoxOk 4 ⟨1279, 1287, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_163 :
    b3b_01ab_evBoxOk 4 ⟨1287, 1295, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_164 :
    b3b_01ab_evBoxOk 4 ⟨1295, 1303, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_165 :
    b3b_01ab_evBoxOk 4 ⟨1303, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_166 :
    b3b_01ab_evBoxOk 4 ⟨1311, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_167 :
    b3b_01ab_evBoxOk 4 ⟨1319, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_168 :
    b3b_01ab_evBoxOk 4 ⟨1327, 1335, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_169 :
    b3b_01ab_evBoxOk 4 ⟨1335, 1343, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_170 :
    b3b_01ab_evBoxOk 4 ⟨1343, 1351, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_171 :
    b3b_01ab_evBoxOk 4 ⟨1351, 1359, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_172 :
    b3b_01ab_evBoxOk 4 ⟨1359, 1367, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_173 :
    b3b_01ab_evBoxOk 4 ⟨1367, 1375, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_174 :
    b3b_01ab_evBoxOk 4 ⟨1375, 1383, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_175 :
    b3b_01ab_evBoxOk 4 ⟨1383, 1391, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_176 :
    b3b_01ab_evBoxOk 4 ⟨1391, 1399, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_177 :
    b3b_01ab_evBoxOk 4 ⟨1399, 1407, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_178 :
    b3b_01ab_evBoxOk 4 ⟨1407, 1415, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_179 :
    b3b_01ab_evBoxOk 4 ⟨1415, 1423, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_180 :
    b3b_01ab_evBoxOk 4 ⟨1423, 1439, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_181 :
    b3b_01ab_evBoxOk 4 ⟨1439, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_182 :
    b3b_01ab_evBoxOk 4 ⟨1455, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_183 :
    b3b_01ab_evBoxOk 4 ⟨1471, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_184 :
    b3b_01ab_evBoxOk 4 ⟨1487, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_185 :
    b3b_01ab_evBoxOk 4 ⟨1503, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_186 :
    b3b_01ab_evBoxOk 4 ⟨1519, 1535, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_187 :
    b3b_01ab_evBoxOk 4 ⟨1535, 1551, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_188 :
    b3b_01ab_evBoxOk 4 ⟨1551, 1567, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_189 :
    b3b_01ab_evBoxOk 4 ⟨1567, 1583, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_190 :
    b3b_01ab_evBoxOk 4 ⟨1583, 1599, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_191 :
    b3b_01ab_evBoxOk 4 ⟨1599, 1615, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_192 :
    b3b_01ab_evBoxOk 4 ⟨1615, 1631, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_193 :
    b3b_01ab_evBoxOk 4 ⟨1631, 1647, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_194 :
    b3b_01ab_evBoxOk 4 ⟨1647, 1663, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_195 :
    b3b_01ab_evBoxOk 4 ⟨1663, 1695, 128, 18, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_196 :
    b3b_01ab_evBoxOk 4 ⟨1695, 1727, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_197 :
    b3b_01ab_evBoxOk 4 ⟨1727, 1759, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_198 :
    b3b_01ab_evBoxOk 4 ⟨1759, 1791, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_199 :
    b3b_01ab_evBoxOk 4 ⟨1791, 1823, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_200 :
    b3b_01ab_evBoxOk 4 ⟨1823, 1855, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_201 :
    b3b_01ab_evBoxOk 4 ⟨1855, 1887, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_202 :
    b3b_01ab_evBoxOk 4 ⟨1887, 1919, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_203 :
    b3b_01ab_evBoxOk 4 ⟨1919, 1951, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_204 :
    b3b_01ab_evBoxOk 4 ⟨1951, 1983, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_205 :
    b3b_01ab_evBoxOk 4 ⟨1983, 2015, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_206 :
    b3b_01ab_evBoxOk 4 ⟨2015, 2047, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_207 :
    b3b_01ab_evBoxOk 4 ⟨2047, 2079, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_208 :
    b3b_01ab_evBoxOk 4 ⟨2079, 2111, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_209 :
    b3b_01ab_evBoxOk 4 ⟨2111, 2143, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_210 :
    b3b_01ab_evBoxOk 4 ⟨2143, 2175, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_211 :
    b3b_01ab_evBoxOk 4 ⟨2175, 2207, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_212 :
    b3b_01ab_evBoxOk 4 ⟨2207, 2271, 128, 16, 6, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_213 :
    b3b_01ab_evBoxOk 4 ⟨2271, 2335, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_214 :
    b3b_01ab_evBoxOk 4 ⟨2335, 2399, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_215 :
    b3b_01ab_evBoxOk 4 ⟨2399, 2463, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_216 :
    b3b_01ab_evBoxOk 4 ⟨2463, 2527, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_217 :
    b3b_01ab_evBoxOk 4 ⟨2527, 2591, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_218 :
    b3b_01ab_evBoxOk 4 ⟨2591, 2655, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_219 :
    b3b_01ab_evBoxOk 4 ⟨2655, 2719, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_220 :
    b3b_01ab_evBoxOk 4 ⟨2719, 2783, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_221 :
    b3b_01ab_evBoxOk 4 ⟨2783, 2847, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_222 :
    b3b_01ab_evBoxOk 4 ⟨2847, 2911, 128, 13, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_223 :
    b3b_01ab_evBoxOk 4 ⟨2911, 2975, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_224 :
    b3b_01ab_evBoxOk 4 ⟨2975, 3039, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_225 :
    b3b_01ab_evBoxOk 4 ⟨3039, 3103, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_226 :
    b3b_01ab_evBoxOk 4 ⟨3103, 3167, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_227 :
    b3b_01ab_evBoxOk 4 ⟨3167, 3231, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_228 :
    b3b_01ab_evBoxOk 4 ⟨3231, 3295, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_229 :
    b3b_01ab_evBoxOk 4 ⟨3295, 3359, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_230 :
    b3b_01ab_evBoxOk 4 ⟨3359, 3423, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_231 :
    b3b_01ab_evBoxOk 4 ⟨3423, 3551, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_232 :
    b3b_01ab_evBoxOk 4 ⟨3551, 3679, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_233 :
    b3b_01ab_evBoxOk 4 ⟨3679, 3807, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_234 :
    b3b_01ab_evBoxOk 4 ⟨3807, 3935, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_235 :
    b3b_01ab_evBoxOk 4 ⟨3935, 4063, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_236 :
    b3b_01ab_evBoxOk 4 ⟨4063, 4191, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_237 :
    b3b_01ab_evBoxOk 4 ⟨4191, 4319, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_238 :
    b3b_01ab_evBoxOk 4 ⟨4319, 4447, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_239 :
    b3b_01ab_evBoxOk 4 ⟨4447, 4575, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_240 :
    b3b_01ab_evBoxOk 4 ⟨4575, 4703, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_241 :
    b3b_01ab_evBoxOk 4 ⟨4703, 4831, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_242 :
    b3b_01ab_evBoxOk 4 ⟨4831, 4959, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_243 :
    b3b_01ab_evBoxOk 4 ⟨4959, 5087, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_244 :
    b3b_01ab_evBoxOk 4 ⟨5087, 5215, 128, 5, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_245 :
    b3b_01ab_evBoxOk 4 ⟨5215, 5343, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_246 :
    b3b_01ab_evBoxOk 4 ⟨5343, 5471, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_247 :
    b3b_01ab_evBoxOk 4 ⟨5471, 5599, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_248 :
    b3b_01ab_evBoxOk 4 ⟨5599, 5727, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_249 :
    b3b_01ab_evBoxOk 4 ⟨5727, 5983, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_250 :
    b3b_01ab_evBoxOk 4 ⟨5983, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem b3b_01ab_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      835 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      5 1 (b3b_01ab_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_59 <|
  hr
private theorem b3b_01ab_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      1075 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      835 128 (b3b_01ab_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_119 <|
  hr
private theorem b3b_01ab_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      1423 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      1075 128 (b3b_01ab_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_179 <|
  hr
private theorem b3b_01ab_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      4575 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      1423 128 (b3b_01ab_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_239 <|
  hr
private theorem b3b_01ab_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      4575 128 b3b_01ab_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) b3b_01ab_ev4_250 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem b3b_01ab_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_01ab_m11 b3b_01ab_m12 b3b_01ab_m22
      b3b_01ab_m11Col b3b_01ab_m12Col b3b_01ab_m22Col
      b3b_01ab_hsI b3b_01ab_hσI b3b_01ab_heI
      4 48 1
      5 1 b3b_01ab_ev4_boxes = true :=
  b3b_01ab_ev4_ok_s0 <|
  b3b_01ab_ev4_ok_s1 <|
  b3b_01ab_ev4_ok_s2 <|
  b3b_01ab_ev4_ok_s3 <|
  b3b_01ab_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
