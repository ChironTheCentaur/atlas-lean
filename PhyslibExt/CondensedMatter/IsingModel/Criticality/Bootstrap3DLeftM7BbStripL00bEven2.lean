/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00bCore

/-!
# Mixed Even Chunk 2 for `[0.512,0.5135]x[1.355625,1.3575]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bbsl_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00b_ev4_0 :
    m7bbsl_00b_evBoxOk 4 ⟨640, 641, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_1 :
    m7bbsl_00b_evBoxOk 4 ⟨641, 643, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_2 :
    m7bbsl_00b_evBoxOk 4 ⟨643, 647, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_3 :
    m7bbsl_00b_evBoxOk 4 ⟨647, 651, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_4 :
    m7bbsl_00b_evBoxOk 4 ⟨651, 655, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_5 :
    m7bbsl_00b_evBoxOk 4 ⟨655, 659, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_6 :
    m7bbsl_00b_evBoxOk 4 ⟨659, 661, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_7 :
    m7bbsl_00b_evBoxOk 4 ⟨661, 663, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_8 :
    m7bbsl_00b_evBoxOk 4 ⟨663, 665, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_9 :
    m7bbsl_00b_evBoxOk 4 ⟨665, 667, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_10 :
    m7bbsl_00b_evBoxOk 4 ⟨667, 669, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_11 :
    m7bbsl_00b_evBoxOk 4 ⟨669, 671, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_12 :
    m7bbsl_00b_evBoxOk 4 ⟨671, 673, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_13 :
    m7bbsl_00b_evBoxOk 4 ⟨673, 675, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_14 :
    m7bbsl_00b_evBoxOk 4 ⟨675, 677, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_15 :
    m7bbsl_00b_evBoxOk 4 ⟨677, 679, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_16 :
    m7bbsl_00b_evBoxOk 4 ⟨679, 681, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_17 :
    m7bbsl_00b_evBoxOk 4 ⟨681, 683, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_18 :
    m7bbsl_00b_evBoxOk 4 ⟨683, 685, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_19 :
    m7bbsl_00b_evBoxOk 4 ⟨685, 687, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_20 :
    m7bbsl_00b_evBoxOk 4 ⟨687, 689, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_21 :
    m7bbsl_00b_evBoxOk 4 ⟨689, 691, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_22 :
    m7bbsl_00b_evBoxOk 4 ⟨691, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_23 :
    m7bbsl_00b_evBoxOk 4 ⟨693, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_24 :
    m7bbsl_00b_evBoxOk 4 ⟨695, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_25 :
    m7bbsl_00b_evBoxOk 4 ⟨697, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_26 :
    m7bbsl_00b_evBoxOk 4 ⟨699, 701, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_27 :
    m7bbsl_00b_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_28 :
    m7bbsl_00b_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_29 :
    m7bbsl_00b_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_30 :
    m7bbsl_00b_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_31 :
    m7bbsl_00b_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_32 :
    m7bbsl_00b_evBoxOk 4 ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_33 :
    m7bbsl_00b_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_34 :
    m7bbsl_00b_evBoxOk 4 ⟨715, 717, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_35 :
    m7bbsl_00b_evBoxOk 4 ⟨717, 719, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_36 :
    m7bbsl_00b_evBoxOk 4 ⟨719, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_37 :
    m7bbsl_00b_evBoxOk 4 ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_38 :
    m7bbsl_00b_evBoxOk 4 ⟨727, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_39 :
    m7bbsl_00b_evBoxOk 4 ⟨731, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_40 :
    m7bbsl_00b_evBoxOk 4 ⟨735, 739, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_41 :
    m7bbsl_00b_evBoxOk 4 ⟨739, 743, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_42 :
    m7bbsl_00b_evBoxOk 4 ⟨743, 747, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_43 :
    m7bbsl_00b_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_44 :
    m7bbsl_00b_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_45 :
    m7bbsl_00b_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_46 :
    m7bbsl_00b_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_47 :
    m7bbsl_00b_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_48 :
    m7bbsl_00b_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_49 :
    m7bbsl_00b_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_50 :
    m7bbsl_00b_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_51 :
    m7bbsl_00b_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_52 :
    m7bbsl_00b_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_53 :
    m7bbsl_00b_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_54 :
    m7bbsl_00b_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_55 :
    m7bbsl_00b_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_56 :
    m7bbsl_00b_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_57 :
    m7bbsl_00b_evBoxOk 4 ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_58 :
    m7bbsl_00b_evBoxOk 4 ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_59 :
    m7bbsl_00b_evBoxOk 4 ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_60 :
    m7bbsl_00b_evBoxOk 4 ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_61 :
    m7bbsl_00b_evBoxOk 4 ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_62 :
    m7bbsl_00b_evBoxOk 4 ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_63 :
    m7bbsl_00b_evBoxOk 4 ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_64 :
    m7bbsl_00b_evBoxOk 4 ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_65 :
    m7bbsl_00b_evBoxOk 4 ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_66 :
    m7bbsl_00b_evBoxOk 4 ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_67 :
    m7bbsl_00b_evBoxOk 4 ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_68 :
    m7bbsl_00b_evBoxOk 4 ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_69 :
    m7bbsl_00b_evBoxOk 4 ⟨851, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_70 :
    m7bbsl_00b_evBoxOk 4 ⟨855, 859, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_71 :
    m7bbsl_00b_evBoxOk 4 ⟨859, 863, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_72 :
    m7bbsl_00b_evBoxOk 4 ⟨863, 867, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_73 :
    m7bbsl_00b_evBoxOk 4 ⟨867, 871, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_74 :
    m7bbsl_00b_evBoxOk 4 ⟨871, 875, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_75 :
    m7bbsl_00b_evBoxOk 4 ⟨875, 879, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_76 :
    m7bbsl_00b_evBoxOk 4 ⟨879, 883, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_77 :
    m7bbsl_00b_evBoxOk 4 ⟨883, 887, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_78 :
    m7bbsl_00b_evBoxOk 4 ⟨887, 891, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_79 :
    m7bbsl_00b_evBoxOk 4 ⟨891, 895, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_80 :
    m7bbsl_00b_evBoxOk 4 ⟨895, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_81 :
    m7bbsl_00b_evBoxOk 4 ⟨899, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_82 :
    m7bbsl_00b_evBoxOk 4 ⟨903, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_83 :
    m7bbsl_00b_evBoxOk 4 ⟨907, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_84 :
    m7bbsl_00b_evBoxOk 4 ⟨911, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_85 :
    m7bbsl_00b_evBoxOk 4 ⟨915, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_86 :
    m7bbsl_00b_evBoxOk 4 ⟨919, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_87 :
    m7bbsl_00b_evBoxOk 4 ⟨923, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_88 :
    m7bbsl_00b_evBoxOk 4 ⟨927, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_89 :
    m7bbsl_00b_evBoxOk 4 ⟨931, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_90 :
    m7bbsl_00b_evBoxOk 4 ⟨935, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_91 :
    m7bbsl_00b_evBoxOk 4 ⟨939, 943, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_92 :
    m7bbsl_00b_evBoxOk 4 ⟨943, 947, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_93 :
    m7bbsl_00b_evBoxOk 4 ⟨947, 949, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_94 :
    m7bbsl_00b_evBoxOk 4 ⟨949, 951, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_95 :
    m7bbsl_00b_evBoxOk 4 ⟨951, 953, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_96 :
    m7bbsl_00b_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_97 :
    m7bbsl_00b_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_98 :
    m7bbsl_00b_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_99 :
    m7bbsl_00b_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_100 :
    m7bbsl_00b_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_101 :
    m7bbsl_00b_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_102 :
    m7bbsl_00b_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_103 :
    m7bbsl_00b_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_104 :
    m7bbsl_00b_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_105 :
    m7bbsl_00b_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_106 :
    m7bbsl_00b_evBoxOk 4 ⟨973, 975, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_107 :
    m7bbsl_00b_evBoxOk 4 ⟨975, 977, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_108 :
    m7bbsl_00b_evBoxOk 4 ⟨977, 979, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_109 :
    m7bbsl_00b_evBoxOk 4 ⟨979, 981, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_110 :
    m7bbsl_00b_evBoxOk 4 ⟨981, 983, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_111 :
    m7bbsl_00b_evBoxOk 4 ⟨983, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_112 :
    m7bbsl_00b_evBoxOk 4 ⟨985, 987, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_113 :
    m7bbsl_00b_evBoxOk 4 ⟨987, 989, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_114 :
    m7bbsl_00b_evBoxOk 4 ⟨989, 991, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_115 :
    m7bbsl_00b_evBoxOk 4 ⟨991, 993, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_116 :
    m7bbsl_00b_evBoxOk 4 ⟨993, 995, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_117 :
    m7bbsl_00b_evBoxOk 4 ⟨995, 997, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_118 :
    m7bbsl_00b_evBoxOk 4 ⟨997, 999, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_119 :
    m7bbsl_00b_evBoxOk 4 ⟨999, 1001, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_120 :
    m7bbsl_00b_evBoxOk 4 ⟨1001, 1003, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_121 :
    m7bbsl_00b_evBoxOk 4 ⟨1003, 1005, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_122 :
    m7bbsl_00b_evBoxOk 4 ⟨1005, 1009, 128, 21, 8, 2⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_123 :
    m7bbsl_00b_evBoxOk 4 ⟨1009, 1013, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_124 :
    m7bbsl_00b_evBoxOk 4 ⟨1013, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_125 :
    m7bbsl_00b_evBoxOk 4 ⟨1017, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_126 :
    m7bbsl_00b_evBoxOk 4 ⟨1021, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_127 :
    m7bbsl_00b_evBoxOk 4 ⟨1025, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_128 :
    m7bbsl_00b_evBoxOk 4 ⟨1029, 1033, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_129 :
    m7bbsl_00b_evBoxOk 4 ⟨1033, 1037, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_130 :
    m7bbsl_00b_evBoxOk 4 ⟨1037, 1041, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_131 :
    m7bbsl_00b_evBoxOk 4 ⟨1041, 1045, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_132 :
    m7bbsl_00b_evBoxOk 4 ⟨1045, 1049, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_133 :
    m7bbsl_00b_evBoxOk 4 ⟨1049, 1053, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_134 :
    m7bbsl_00b_evBoxOk 4 ⟨1053, 1057, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_135 :
    m7bbsl_00b_evBoxOk 4 ⟨1057, 1061, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_136 :
    m7bbsl_00b_evBoxOk 4 ⟨1061, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_137 :
    m7bbsl_00b_evBoxOk 4 ⟨1065, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_138 :
    m7bbsl_00b_evBoxOk 4 ⟨1069, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_139 :
    m7bbsl_00b_evBoxOk 4 ⟨1073, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_140 :
    m7bbsl_00b_evBoxOk 4 ⟨1077, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_141 :
    m7bbsl_00b_evBoxOk 4 ⟨1081, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_142 :
    m7bbsl_00b_evBoxOk 4 ⟨1085, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_143 :
    m7bbsl_00b_evBoxOk 4 ⟨1089, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_144 :
    m7bbsl_00b_evBoxOk 4 ⟨1093, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_145 :
    m7bbsl_00b_evBoxOk 4 ⟨1097, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_146 :
    m7bbsl_00b_evBoxOk 4 ⟨1101, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_147 :
    m7bbsl_00b_evBoxOk 4 ⟨1105, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_148 :
    m7bbsl_00b_evBoxOk 4 ⟨1109, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_149 :
    m7bbsl_00b_evBoxOk 4 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_150 :
    m7bbsl_00b_evBoxOk 4 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_151 :
    m7bbsl_00b_evBoxOk 4 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_152 :
    m7bbsl_00b_evBoxOk 4 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_153 :
    m7bbsl_00b_evBoxOk 4 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_154 :
    m7bbsl_00b_evBoxOk 4 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_155 :
    m7bbsl_00b_evBoxOk 4 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_156 :
    m7bbsl_00b_evBoxOk 4 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_157 :
    m7bbsl_00b_evBoxOk 4 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_158 :
    m7bbsl_00b_evBoxOk 4 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_159 :
    m7bbsl_00b_evBoxOk 4 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_160 :
    m7bbsl_00b_evBoxOk 4 ⟨1157, 1161, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_161 :
    m7bbsl_00b_evBoxOk 4 ⟨1161, 1165, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_162 :
    m7bbsl_00b_evBoxOk 4 ⟨1165, 1169, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_163 :
    m7bbsl_00b_evBoxOk 4 ⟨1169, 1173, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_164 :
    m7bbsl_00b_evBoxOk 4 ⟨1173, 1177, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_165 :
    m7bbsl_00b_evBoxOk 4 ⟨1177, 1181, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_166 :
    m7bbsl_00b_evBoxOk 4 ⟨1181, 1185, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_167 :
    m7bbsl_00b_evBoxOk 4 ⟨1185, 1189, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_168 :
    m7bbsl_00b_evBoxOk 4 ⟨1189, 1193, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_169 :
    m7bbsl_00b_evBoxOk 4 ⟨1193, 1197, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_170 :
    m7bbsl_00b_evBoxOk 4 ⟨1197, 1201, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_171 :
    m7bbsl_00b_evBoxOk 4 ⟨1201, 1205, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_172 :
    m7bbsl_00b_evBoxOk 4 ⟨1205, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_173 :
    m7bbsl_00b_evBoxOk 4 ⟨1209, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_174 :
    m7bbsl_00b_evBoxOk 4 ⟨1213, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_175 :
    m7bbsl_00b_evBoxOk 4 ⟨1217, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_176 :
    m7bbsl_00b_evBoxOk 4 ⟨1221, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_177 :
    m7bbsl_00b_evBoxOk 4 ⟨1225, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_178 :
    m7bbsl_00b_evBoxOk 4 ⟨1229, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_179 :
    m7bbsl_00b_evBoxOk 4 ⟨1233, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_180 :
    m7bbsl_00b_evBoxOk 4 ⟨1237, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_181 :
    m7bbsl_00b_evBoxOk 4 ⟨1241, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_182 :
    m7bbsl_00b_evBoxOk 4 ⟨1245, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_183 :
    m7bbsl_00b_evBoxOk 4 ⟨1249, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_184 :
    m7bbsl_00b_evBoxOk 4 ⟨1253, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_185 :
    m7bbsl_00b_evBoxOk 4 ⟨1257, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_186 :
    m7bbsl_00b_evBoxOk 4 ⟨1261, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_187 :
    m7bbsl_00b_evBoxOk 4 ⟨1265, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_188 :
    m7bbsl_00b_evBoxOk 4 ⟨1269, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_189 :
    m7bbsl_00b_evBoxOk 4 ⟨1273, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_190 :
    m7bbsl_00b_evBoxOk 4 ⟨1277, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_191 :
    m7bbsl_00b_evBoxOk 4 ⟨1281, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_192 :
    m7bbsl_00b_evBoxOk 4 ⟨1285, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_193 :
    m7bbsl_00b_evBoxOk 4 ⟨1289, 1293, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_194 :
    m7bbsl_00b_evBoxOk 4 ⟨1293, 1297, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_195 :
    m7bbsl_00b_evBoxOk 4 ⟨1297, 1301, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_196 :
    m7bbsl_00b_evBoxOk 4 ⟨1301, 1305, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_197 :
    m7bbsl_00b_evBoxOk 4 ⟨1305, 1309, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_198 :
    m7bbsl_00b_evBoxOk 4 ⟨1309, 1313, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_199 :
    m7bbsl_00b_evBoxOk 4 ⟨1313, 1317, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_200 :
    m7bbsl_00b_evBoxOk 4 ⟨1317, 1321, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_201 :
    m7bbsl_00b_evBoxOk 4 ⟨1321, 1325, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_202 :
    m7bbsl_00b_evBoxOk 4 ⟨1325, 1329, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_203 :
    m7bbsl_00b_evBoxOk 4 ⟨1329, 1333, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_204 :
    m7bbsl_00b_evBoxOk 4 ⟨1333, 1337, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_205 :
    m7bbsl_00b_evBoxOk 4 ⟨1337, 1341, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_206 :
    m7bbsl_00b_evBoxOk 4 ⟨1341, 1345, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_207 :
    m7bbsl_00b_evBoxOk 4 ⟨1345, 1349, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_208 :
    m7bbsl_00b_evBoxOk 4 ⟨1349, 1353, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_209 :
    m7bbsl_00b_evBoxOk 4 ⟨1353, 1357, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_210 :
    m7bbsl_00b_evBoxOk 4 ⟨1357, 1361, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_211 :
    m7bbsl_00b_evBoxOk 4 ⟨1361, 1365, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_212 :
    m7bbsl_00b_evBoxOk 4 ⟨1365, 1369, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_213 :
    m7bbsl_00b_evBoxOk 4 ⟨1369, 1373, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_214 :
    m7bbsl_00b_evBoxOk 4 ⟨1373, 1377, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_215 :
    m7bbsl_00b_evBoxOk 4 ⟨1377, 1381, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_216 :
    m7bbsl_00b_evBoxOk 4 ⟨1381, 1385, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_217 :
    m7bbsl_00b_evBoxOk 4 ⟨1385, 1393, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_218 :
    m7bbsl_00b_evBoxOk 4 ⟨1393, 1401, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_219 :
    m7bbsl_00b_evBoxOk 4 ⟨1401, 1409, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_220 :
    m7bbsl_00b_evBoxOk 4 ⟨1409, 1417, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_221 :
    m7bbsl_00b_evBoxOk 4 ⟨1417, 1425, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_222 :
    m7bbsl_00b_evBoxOk 4 ⟨1425, 1433, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_223 :
    m7bbsl_00b_evBoxOk 4 ⟨1433, 1441, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_224 :
    m7bbsl_00b_evBoxOk 4 ⟨1441, 1449, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_225 :
    m7bbsl_00b_evBoxOk 4 ⟨1449, 1457, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_226 :
    m7bbsl_00b_evBoxOk 4 ⟨1457, 1465, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_227 :
    m7bbsl_00b_evBoxOk 4 ⟨1465, 1473, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_228 :
    m7bbsl_00b_evBoxOk 4 ⟨1473, 1481, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_229 :
    m7bbsl_00b_evBoxOk 4 ⟨1481, 1489, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_230 :
    m7bbsl_00b_evBoxOk 4 ⟨1489, 1497, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_231 :
    m7bbsl_00b_evBoxOk 4 ⟨1497, 1505, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_232 :
    m7bbsl_00b_evBoxOk 4 ⟨1505, 1513, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_233 :
    m7bbsl_00b_evBoxOk 4 ⟨1513, 1521, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_234 :
    m7bbsl_00b_evBoxOk 4 ⟨1521, 1529, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_235 :
    m7bbsl_00b_evBoxOk 4 ⟨1529, 1537, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_236 :
    m7bbsl_00b_evBoxOk 4 ⟨1537, 1553, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_237 :
    m7bbsl_00b_evBoxOk 4 ⟨1553, 1569, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_238 :
    m7bbsl_00b_evBoxOk 4 ⟨1569, 1585, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_239 :
    m7bbsl_00b_evBoxOk 4 ⟨1585, 1601, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_240 :
    m7bbsl_00b_evBoxOk 4 ⟨1601, 1617, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_241 :
    m7bbsl_00b_evBoxOk 4 ⟨1617, 1633, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_242 :
    m7bbsl_00b_evBoxOk 4 ⟨1633, 1649, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_243 :
    m7bbsl_00b_evBoxOk 4 ⟨1649, 1665, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_244 :
    m7bbsl_00b_evBoxOk 4 ⟨1665, 1681, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_245 :
    m7bbsl_00b_evBoxOk 4 ⟨1681, 1697, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_246 :
    m7bbsl_00b_evBoxOk 4 ⟨1697, 1713, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_247 :
    m7bbsl_00b_evBoxOk 4 ⟨1713, 1729, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_248 :
    m7bbsl_00b_evBoxOk 4 ⟨1729, 1745, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_249 :
    m7bbsl_00b_evBoxOk 4 ⟨1745, 1761, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_250 :
    m7bbsl_00b_evBoxOk 4 ⟨1761, 1777, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_251 :
    m7bbsl_00b_evBoxOk 4 ⟨1777, 1793, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_252 :
    m7bbsl_00b_evBoxOk 4 ⟨1793, 1809, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_253 :
    m7bbsl_00b_evBoxOk 4 ⟨1809, 1825, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_254 :
    m7bbsl_00b_evBoxOk 4 ⟨1825, 1857, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_255 :
    m7bbsl_00b_evBoxOk 4 ⟨1857, 1889, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_256 :
    m7bbsl_00b_evBoxOk 4 ⟨1889, 1921, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_257 :
    m7bbsl_00b_evBoxOk 4 ⟨1921, 1953, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_258 :
    m7bbsl_00b_evBoxOk 4 ⟨1953, 1985, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_259 :
    m7bbsl_00b_evBoxOk 4 ⟨1985, 2017, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_260 :
    m7bbsl_00b_evBoxOk 4 ⟨2017, 2049, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_261 :
    m7bbsl_00b_evBoxOk 4 ⟨2049, 2081, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_262 :
    m7bbsl_00b_evBoxOk 4 ⟨2081, 2113, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_263 :
    m7bbsl_00b_evBoxOk 4 ⟨2113, 2145, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_264 :
    m7bbsl_00b_evBoxOk 4 ⟨2145, 2177, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_265 :
    m7bbsl_00b_evBoxOk 4 ⟨2177, 2209, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_266 :
    m7bbsl_00b_evBoxOk 4 ⟨2209, 2241, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_267 :
    m7bbsl_00b_evBoxOk 4 ⟨2241, 2273, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_268 :
    m7bbsl_00b_evBoxOk 4 ⟨2273, 2305, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_269 :
    m7bbsl_00b_evBoxOk 4 ⟨2305, 2337, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_270 :
    m7bbsl_00b_evBoxOk 4 ⟨2337, 2369, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_271 :
    m7bbsl_00b_evBoxOk 4 ⟨2369, 2401, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_272 :
    m7bbsl_00b_evBoxOk 4 ⟨2401, 2433, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_273 :
    m7bbsl_00b_evBoxOk 4 ⟨2433, 2465, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_274 :
    m7bbsl_00b_evBoxOk 4 ⟨2465, 2529, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_275 :
    m7bbsl_00b_evBoxOk 4 ⟨2529, 2593, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_276 :
    m7bbsl_00b_evBoxOk 4 ⟨2593, 2657, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_277 :
    m7bbsl_00b_evBoxOk 4 ⟨2657, 2721, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_278 :
    m7bbsl_00b_evBoxOk 4 ⟨2721, 2785, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_279 :
    m7bbsl_00b_evBoxOk 4 ⟨2785, 2849, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_280 :
    m7bbsl_00b_evBoxOk 4 ⟨2849, 2913, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_281 :
    m7bbsl_00b_evBoxOk 4 ⟨2913, 2977, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_282 :
    m7bbsl_00b_evBoxOk 4 ⟨2977, 3041, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_283 :
    m7bbsl_00b_evBoxOk 4 ⟨3041, 3105, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_284 :
    m7bbsl_00b_evBoxOk 4 ⟨3105, 3169, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_285 :
    m7bbsl_00b_evBoxOk 4 ⟨3169, 3233, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_286 :
    m7bbsl_00b_evBoxOk 4 ⟨3233, 3297, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_287 :
    m7bbsl_00b_evBoxOk 4 ⟨3297, 3361, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_288 :
    m7bbsl_00b_evBoxOk 4 ⟨3361, 3425, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_289 :
    m7bbsl_00b_evBoxOk 4 ⟨3425, 3489, 128, 11, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_290 :
    m7bbsl_00b_evBoxOk 4 ⟨3489, 3553, 128, 11, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_291 :
    m7bbsl_00b_evBoxOk 4 ⟨3553, 3617, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_292 :
    m7bbsl_00b_evBoxOk 4 ⟨3617, 3681, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_293 :
    m7bbsl_00b_evBoxOk 4 ⟨3681, 3745, 128, 10, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_294 :
    m7bbsl_00b_evBoxOk 4 ⟨3745, 3873, 128, 10, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_295 :
    m7bbsl_00b_evBoxOk 4 ⟨3873, 4001, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_296 :
    m7bbsl_00b_evBoxOk 4 ⟨4001, 4129, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_297 :
    m7bbsl_00b_evBoxOk 4 ⟨4129, 4257, 128, 8, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_298 :
    m7bbsl_00b_evBoxOk 4 ⟨4257, 4385, 128, 8, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_299 :
    m7bbsl_00b_evBoxOk 4 ⟨4385, 4513, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_300 :
    m7bbsl_00b_evBoxOk 4 ⟨4513, 4641, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_301 :
    m7bbsl_00b_evBoxOk 4 ⟨4641, 4769, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_302 :
    m7bbsl_00b_evBoxOk 4 ⟨4769, 4897, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_303 :
    m7bbsl_00b_evBoxOk 4 ⟨4897, 5025, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_304 :
    m7bbsl_00b_evBoxOk 4 ⟨5025, 5153, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_305 :
    m7bbsl_00b_evBoxOk 4 ⟨5153, 5281, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_306 :
    m7bbsl_00b_evBoxOk 4 ⟨5281, 5409, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_307 :
    m7bbsl_00b_evBoxOk 4 ⟨5409, 5537, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_308 :
    m7bbsl_00b_evBoxOk 4 ⟨5537, 5665, 128, 3, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_309 :
    m7bbsl_00b_evBoxOk 4 ⟨5665, 5793, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_310 :
    m7bbsl_00b_evBoxOk 4 ⟨5793, 5921, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_311 :
    m7bbsl_00b_evBoxOk 4 ⟨5921, 6144, 128, 1, 1, 1⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      815 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      5 1 (m7bbsl_00b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_59 <|
  hr
private theorem m7bbsl_00b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      1001 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      815 128 (m7bbsl_00b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_119 <|
  hr
private theorem m7bbsl_00b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      1237 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      1001 128 (m7bbsl_00b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_179 <|
  hr
private theorem m7bbsl_00b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      1601 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      1237 128 (m7bbsl_00b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_239 <|
  hr
private theorem m7bbsl_00b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      4513 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      1601 128 (m7bbsl_00b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_299 <|
  hr
private theorem m7bbsl_00b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      4513 128 m7bbsl_00b_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_ev4_311 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bbsl_00b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_m11 m7bbsl_00b_m12 m7bbsl_00b_m22
      m7bbsl_00b_m11Col m7bbsl_00b_m12Col m7bbsl_00b_m22Col
      m7bbsl_00b_hsI m7bbsl_00b_hσI m7bbsl_00b_heI
      4 48 1
      5 1 m7bbsl_00b_ev4_boxes = true :=
  m7bbsl_00b_ev4_ok_s0 <|
  m7bbsl_00b_ev4_ok_s1 <|
  m7bbsl_00b_ev4_ok_s2 <|
  m7bbsl_00b_ev4_ok_s3 <|
  m7bbsl_00b_ev4_ok_s4 <|
  m7bbsl_00b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
