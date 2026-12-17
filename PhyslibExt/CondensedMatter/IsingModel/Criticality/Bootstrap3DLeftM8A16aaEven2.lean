/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8A16aaCore

/-!
# Mixed Even Chunk 2 for `[0.516,0.517]x[1.2,1.20125]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m8a_16aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8a_16aa_ev4_0 :
    m8a_16aa_evBoxOk 4 ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_1 :
    m8a_16aa_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_2 :
    m8a_16aa_evBoxOk 4 ⟨643, 645, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_3 :
    m8a_16aa_evBoxOk 4 ⟨645, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_4 :
    m8a_16aa_evBoxOk 4 ⟨647, 649, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_5 :
    m8a_16aa_evBoxOk 4 ⟨649, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_6 :
    m8a_16aa_evBoxOk 4 ⟨651, 653, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_7 :
    m8a_16aa_evBoxOk 4 ⟨653, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_8 :
    m8a_16aa_evBoxOk 4 ⟨655, 657, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_9 :
    m8a_16aa_evBoxOk 4 ⟨657, 659, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_10 :
    m8a_16aa_evBoxOk 4 ⟨659, 661, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_11 :
    m8a_16aa_evBoxOk 4 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_12 :
    m8a_16aa_evBoxOk 4 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_13 :
    m8a_16aa_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_14 :
    m8a_16aa_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_15 :
    m8a_16aa_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_16 :
    m8a_16aa_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_17 :
    m8a_16aa_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_18 :
    m8a_16aa_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_19 :
    m8a_16aa_evBoxOk 4 ⟨677, 679, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_20 :
    m8a_16aa_evBoxOk 4 ⟨679, 681, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_21 :
    m8a_16aa_evBoxOk 4 ⟨681, 683, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_22 :
    m8a_16aa_evBoxOk 4 ⟨683, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_23 :
    m8a_16aa_evBoxOk 4 ⟨687, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_24 :
    m8a_16aa_evBoxOk 4 ⟨691, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_25 :
    m8a_16aa_evBoxOk 4 ⟨695, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_26 :
    m8a_16aa_evBoxOk 4 ⟨699, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_27 :
    m8a_16aa_evBoxOk 4 ⟨703, 707, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_28 :
    m8a_16aa_evBoxOk 4 ⟨707, 711, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_29 :
    m8a_16aa_evBoxOk 4 ⟨711, 715, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_30 :
    m8a_16aa_evBoxOk 4 ⟨715, 719, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_31 :
    m8a_16aa_evBoxOk 4 ⟨719, 723, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_32 :
    m8a_16aa_evBoxOk 4 ⟨723, 727, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_33 :
    m8a_16aa_evBoxOk 4 ⟨727, 731, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_34 :
    m8a_16aa_evBoxOk 4 ⟨731, 735, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_35 :
    m8a_16aa_evBoxOk 4 ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_36 :
    m8a_16aa_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_37 :
    m8a_16aa_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_38 :
    m8a_16aa_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_39 :
    m8a_16aa_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_40 :
    m8a_16aa_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_41 :
    m8a_16aa_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_42 :
    m8a_16aa_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_43 :
    m8a_16aa_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_44 :
    m8a_16aa_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_45 :
    m8a_16aa_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_46 :
    m8a_16aa_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_47 :
    m8a_16aa_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_48 :
    m8a_16aa_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_49 :
    m8a_16aa_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_50 :
    m8a_16aa_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_51 :
    m8a_16aa_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_52 :
    m8a_16aa_evBoxOk 4 ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_53 :
    m8a_16aa_evBoxOk 4 ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_54 :
    m8a_16aa_evBoxOk 4 ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_55 :
    m8a_16aa_evBoxOk 4 ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_56 :
    m8a_16aa_evBoxOk 4 ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_57 :
    m8a_16aa_evBoxOk 4 ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_58 :
    m8a_16aa_evBoxOk 4 ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_59 :
    m8a_16aa_evBoxOk 4 ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_60 :
    m8a_16aa_evBoxOk 4 ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_61 :
    m8a_16aa_evBoxOk 4 ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_62 :
    m8a_16aa_evBoxOk 4 ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_63 :
    m8a_16aa_evBoxOk 4 ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_64 :
    m8a_16aa_evBoxOk 4 ⟨851, 855, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_65 :
    m8a_16aa_evBoxOk 4 ⟨855, 859, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_66 :
    m8a_16aa_evBoxOk 4 ⟨859, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_67 :
    m8a_16aa_evBoxOk 4 ⟨863, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_68 :
    m8a_16aa_evBoxOk 4 ⟨867, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_69 :
    m8a_16aa_evBoxOk 4 ⟨871, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_70 :
    m8a_16aa_evBoxOk 4 ⟨875, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_71 :
    m8a_16aa_evBoxOk 4 ⟨879, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_72 :
    m8a_16aa_evBoxOk 4 ⟨883, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_73 :
    m8a_16aa_evBoxOk 4 ⟨887, 891, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_74 :
    m8a_16aa_evBoxOk 4 ⟨891, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_75 :
    m8a_16aa_evBoxOk 4 ⟨895, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_76 :
    m8a_16aa_evBoxOk 4 ⟨899, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_77 :
    m8a_16aa_evBoxOk 4 ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_78 :
    m8a_16aa_evBoxOk 4 ⟨907, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_79 :
    m8a_16aa_evBoxOk 4 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_80 :
    m8a_16aa_evBoxOk 4 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_81 :
    m8a_16aa_evBoxOk 4 ⟨919, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_82 :
    m8a_16aa_evBoxOk 4 ⟨923, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_83 :
    m8a_16aa_evBoxOk 4 ⟨927, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_84 :
    m8a_16aa_evBoxOk 4 ⟨931, 935, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_85 :
    m8a_16aa_evBoxOk 4 ⟨935, 939, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_86 :
    m8a_16aa_evBoxOk 4 ⟨939, 943, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_87 :
    m8a_16aa_evBoxOk 4 ⟨943, 947, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_88 :
    m8a_16aa_evBoxOk 4 ⟨947, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_89 :
    m8a_16aa_evBoxOk 4 ⟨951, 955, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_90 :
    m8a_16aa_evBoxOk 4 ⟨955, 959, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_91 :
    m8a_16aa_evBoxOk 4 ⟨959, 963, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_92 :
    m8a_16aa_evBoxOk 4 ⟨963, 967, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_93 :
    m8a_16aa_evBoxOk 4 ⟨967, 971, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_94 :
    m8a_16aa_evBoxOk 4 ⟨971, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_95 :
    m8a_16aa_evBoxOk 4 ⟨975, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_96 :
    m8a_16aa_evBoxOk 4 ⟨979, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_97 :
    m8a_16aa_evBoxOk 4 ⟨983, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_98 :
    m8a_16aa_evBoxOk 4 ⟨987, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_99 :
    m8a_16aa_evBoxOk 4 ⟨991, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_100 :
    m8a_16aa_evBoxOk 4 ⟨995, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_101 :
    m8a_16aa_evBoxOk 4 ⟨999, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_102 :
    m8a_16aa_evBoxOk 4 ⟨1003, 1007, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_103 :
    m8a_16aa_evBoxOk 4 ⟨1007, 1011, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_104 :
    m8a_16aa_evBoxOk 4 ⟨1011, 1015, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_105 :
    m8a_16aa_evBoxOk 4 ⟨1015, 1019, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_106 :
    m8a_16aa_evBoxOk 4 ⟨1019, 1023, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_107 :
    m8a_16aa_evBoxOk 4 ⟨1023, 1027, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_108 :
    m8a_16aa_evBoxOk 4 ⟨1027, 1031, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_109 :
    m8a_16aa_evBoxOk 4 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_110 :
    m8a_16aa_evBoxOk 4 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_111 :
    m8a_16aa_evBoxOk 4 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_112 :
    m8a_16aa_evBoxOk 4 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_113 :
    m8a_16aa_evBoxOk 4 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_114 :
    m8a_16aa_evBoxOk 4 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_115 :
    m8a_16aa_evBoxOk 4 ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_116 :
    m8a_16aa_evBoxOk 4 ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_117 :
    m8a_16aa_evBoxOk 4 ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_118 :
    m8a_16aa_evBoxOk 4 ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_119 :
    m8a_16aa_evBoxOk 4 ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_120 :
    m8a_16aa_evBoxOk 4 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_121 :
    m8a_16aa_evBoxOk 4 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_122 :
    m8a_16aa_evBoxOk 4 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_123 :
    m8a_16aa_evBoxOk 4 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_124 :
    m8a_16aa_evBoxOk 4 ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_125 :
    m8a_16aa_evBoxOk 4 ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_126 :
    m8a_16aa_evBoxOk 4 ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_127 :
    m8a_16aa_evBoxOk 4 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_128 :
    m8a_16aa_evBoxOk 4 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_129 :
    m8a_16aa_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_130 :
    m8a_16aa_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_131 :
    m8a_16aa_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_132 :
    m8a_16aa_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_133 :
    m8a_16aa_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_134 :
    m8a_16aa_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_135 :
    m8a_16aa_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_136 :
    m8a_16aa_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_137 :
    m8a_16aa_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_138 :
    m8a_16aa_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_139 :
    m8a_16aa_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_140 :
    m8a_16aa_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_141 :
    m8a_16aa_evBoxOk 4 ⟨1159, 1167, 128, 20, 8, 2⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_142 :
    m8a_16aa_evBoxOk 4 ⟨1167, 1175, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_143 :
    m8a_16aa_evBoxOk 4 ⟨1175, 1183, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_144 :
    m8a_16aa_evBoxOk 4 ⟨1183, 1191, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_145 :
    m8a_16aa_evBoxOk 4 ⟨1191, 1199, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_146 :
    m8a_16aa_evBoxOk 4 ⟨1199, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_147 :
    m8a_16aa_evBoxOk 4 ⟨1207, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_148 :
    m8a_16aa_evBoxOk 4 ⟨1215, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_149 :
    m8a_16aa_evBoxOk 4 ⟨1223, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_150 :
    m8a_16aa_evBoxOk 4 ⟨1231, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_151 :
    m8a_16aa_evBoxOk 4 ⟨1239, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_152 :
    m8a_16aa_evBoxOk 4 ⟨1247, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_153 :
    m8a_16aa_evBoxOk 4 ⟨1255, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_154 :
    m8a_16aa_evBoxOk 4 ⟨1263, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_155 :
    m8a_16aa_evBoxOk 4 ⟨1271, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_156 :
    m8a_16aa_evBoxOk 4 ⟨1279, 1287, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_157 :
    m8a_16aa_evBoxOk 4 ⟨1287, 1295, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_158 :
    m8a_16aa_evBoxOk 4 ⟨1295, 1303, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_159 :
    m8a_16aa_evBoxOk 4 ⟨1303, 1311, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_160 :
    m8a_16aa_evBoxOk 4 ⟨1311, 1319, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_161 :
    m8a_16aa_evBoxOk 4 ⟨1319, 1327, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_162 :
    m8a_16aa_evBoxOk 4 ⟨1327, 1335, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_163 :
    m8a_16aa_evBoxOk 4 ⟨1335, 1343, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_164 :
    m8a_16aa_evBoxOk 4 ⟨1343, 1351, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_165 :
    m8a_16aa_evBoxOk 4 ⟨1351, 1359, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_166 :
    m8a_16aa_evBoxOk 4 ⟨1359, 1367, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_167 :
    m8a_16aa_evBoxOk 4 ⟨1367, 1375, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_168 :
    m8a_16aa_evBoxOk 4 ⟨1375, 1383, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_169 :
    m8a_16aa_evBoxOk 4 ⟨1383, 1391, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_170 :
    m8a_16aa_evBoxOk 4 ⟨1391, 1399, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_171 :
    m8a_16aa_evBoxOk 4 ⟨1399, 1415, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_172 :
    m8a_16aa_evBoxOk 4 ⟨1415, 1431, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_173 :
    m8a_16aa_evBoxOk 4 ⟨1431, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_174 :
    m8a_16aa_evBoxOk 4 ⟨1447, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_175 :
    m8a_16aa_evBoxOk 4 ⟨1463, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_176 :
    m8a_16aa_evBoxOk 4 ⟨1479, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_177 :
    m8a_16aa_evBoxOk 4 ⟨1495, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_178 :
    m8a_16aa_evBoxOk 4 ⟨1511, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_179 :
    m8a_16aa_evBoxOk 4 ⟨1527, 1543, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_180 :
    m8a_16aa_evBoxOk 4 ⟨1543, 1559, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_181 :
    m8a_16aa_evBoxOk 4 ⟨1559, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_182 :
    m8a_16aa_evBoxOk 4 ⟨1575, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_183 :
    m8a_16aa_evBoxOk 4 ⟨1591, 1607, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_184 :
    m8a_16aa_evBoxOk 4 ⟨1607, 1623, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_185 :
    m8a_16aa_evBoxOk 4 ⟨1623, 1639, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_186 :
    m8a_16aa_evBoxOk 4 ⟨1639, 1655, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_187 :
    m8a_16aa_evBoxOk 4 ⟨1655, 1671, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_188 :
    m8a_16aa_evBoxOk 4 ⟨1671, 1687, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_189 :
    m8a_16aa_evBoxOk 4 ⟨1687, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_190 :
    m8a_16aa_evBoxOk 4 ⟨1719, 1751, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_191 :
    m8a_16aa_evBoxOk 4 ⟨1751, 1783, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_192 :
    m8a_16aa_evBoxOk 4 ⟨1783, 1815, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_193 :
    m8a_16aa_evBoxOk 4 ⟨1815, 1847, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_194 :
    m8a_16aa_evBoxOk 4 ⟨1847, 1879, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_195 :
    m8a_16aa_evBoxOk 4 ⟨1879, 1911, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_196 :
    m8a_16aa_evBoxOk 4 ⟨1911, 1943, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_197 :
    m8a_16aa_evBoxOk 4 ⟨1943, 1975, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_198 :
    m8a_16aa_evBoxOk 4 ⟨1975, 2007, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_199 :
    m8a_16aa_evBoxOk 4 ⟨2007, 2039, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_200 :
    m8a_16aa_evBoxOk 4 ⟨2039, 2071, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_201 :
    m8a_16aa_evBoxOk 4 ⟨2071, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_202 :
    m8a_16aa_evBoxOk 4 ⟨2103, 2135, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_203 :
    m8a_16aa_evBoxOk 4 ⟨2135, 2167, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_204 :
    m8a_16aa_evBoxOk 4 ⟨2167, 2199, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_205 :
    m8a_16aa_evBoxOk 4 ⟨2199, 2231, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_206 :
    m8a_16aa_evBoxOk 4 ⟨2231, 2295, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_207 :
    m8a_16aa_evBoxOk 4 ⟨2295, 2359, 128, 16, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_208 :
    m8a_16aa_evBoxOk 4 ⟨2359, 2423, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_209 :
    m8a_16aa_evBoxOk 4 ⟨2423, 2487, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_210 :
    m8a_16aa_evBoxOk 4 ⟨2487, 2551, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_211 :
    m8a_16aa_evBoxOk 4 ⟨2551, 2615, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_212 :
    m8a_16aa_evBoxOk 4 ⟨2615, 2679, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_213 :
    m8a_16aa_evBoxOk 4 ⟨2679, 2743, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_214 :
    m8a_16aa_evBoxOk 4 ⟨2743, 2807, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_215 :
    m8a_16aa_evBoxOk 4 ⟨2807, 2871, 128, 14, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_216 :
    m8a_16aa_evBoxOk 4 ⟨2871, 2935, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_217 :
    m8a_16aa_evBoxOk 4 ⟨2935, 2999, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_218 :
    m8a_16aa_evBoxOk 4 ⟨2999, 3063, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_219 :
    m8a_16aa_evBoxOk 4 ⟨3063, 3127, 128, 13, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_220 :
    m8a_16aa_evBoxOk 4 ⟨3127, 3191, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_221 :
    m8a_16aa_evBoxOk 4 ⟨3191, 3255, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_222 :
    m8a_16aa_evBoxOk 4 ⟨3255, 3319, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_223 :
    m8a_16aa_evBoxOk 4 ⟨3319, 3383, 128, 12, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_224 :
    m8a_16aa_evBoxOk 4 ⟨3383, 3511, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_225 :
    m8a_16aa_evBoxOk 4 ⟨3511, 3639, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_226 :
    m8a_16aa_evBoxOk 4 ⟨3639, 3767, 128, 10, 4, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_227 :
    m8a_16aa_evBoxOk 4 ⟨3767, 3895, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_228 :
    m8a_16aa_evBoxOk 4 ⟨3895, 4023, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_229 :
    m8a_16aa_evBoxOk 4 ⟨4023, 4151, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_230 :
    m8a_16aa_evBoxOk 4 ⟨4151, 4279, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_231 :
    m8a_16aa_evBoxOk 4 ⟨4279, 4407, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_232 :
    m8a_16aa_evBoxOk 4 ⟨4407, 4535, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_233 :
    m8a_16aa_evBoxOk 4 ⟨4535, 4663, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_234 :
    m8a_16aa_evBoxOk 4 ⟨4663, 4791, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_235 :
    m8a_16aa_evBoxOk 4 ⟨4791, 4919, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_236 :
    m8a_16aa_evBoxOk 4 ⟨4919, 5047, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_237 :
    m8a_16aa_evBoxOk 4 ⟨5047, 5175, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_238 :
    m8a_16aa_evBoxOk 4 ⟨5175, 5303, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_239 :
    m8a_16aa_evBoxOk 4 ⟨5303, 5431, 128, 4, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_240 :
    m8a_16aa_evBoxOk 4 ⟨5431, 5559, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_241 :
    m8a_16aa_evBoxOk 4 ⟨5559, 5687, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_242 :
    m8a_16aa_evBoxOk 4 ⟨5687, 5815, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_243 :
    m8a_16aa_evBoxOk 4 ⟨5815, 6071, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_244 :
    m8a_16aa_evBoxOk 4 ⟨6071, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m8a_16aa_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      835 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      5 1 (m8a_16aa_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_59 <|
  hr
private theorem m8a_16aa_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      1075 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      835 128 (m8a_16aa_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_119 <|
  hr
private theorem m8a_16aa_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      1543 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      1075 128 (m8a_16aa_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_179 <|
  hr
private theorem m8a_16aa_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      5431 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      1543 128 (m8a_16aa_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_239 <|
  hr
private theorem m8a_16aa_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      5431 128 m8a_16aa_ev4_boxes_c4 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m8a_16aa_ev4_244 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m8a_16aa_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8a_16aa_m11 m8a_16aa_m12 m8a_16aa_m22
      m8a_16aa_m11Col m8a_16aa_m12Col m8a_16aa_m22Col
      m8a_16aa_hsI m8a_16aa_hσI m8a_16aa_heI
      4 48 1
      5 1 m8a_16aa_ev4_boxes = true :=
  m8a_16aa_ev4_ok_s0 <|
  m8a_16aa_ev4_ok_s1 <|
  m8a_16aa_ev4_ok_s2 <|
  m8a_16aa_ev4_ok_s3 <|
  m8a_16aa_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
