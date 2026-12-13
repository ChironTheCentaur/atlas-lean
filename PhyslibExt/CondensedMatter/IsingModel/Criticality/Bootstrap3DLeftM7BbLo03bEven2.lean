/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo03bCore

/-!
# Mixed Even Chunk 2 for `[0.512,0.5135]x[1.348125,1.35]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bblo_03b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_03b_ev4_0 :
    m7bblo_03b_evBoxOk 4 ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_1 :
    m7bblo_03b_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_2 :
    m7bblo_03b_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_3 :
    m7bblo_03b_evBoxOk 4 ⟨325, 327, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_4 :
    m7bblo_03b_evBoxOk 4 ⟨327, 329, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_5 :
    m7bblo_03b_evBoxOk 4 ⟨329, 331, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_6 :
    m7bblo_03b_evBoxOk 4 ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_7 :
    m7bblo_03b_evBoxOk 4 ⟨333, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_8 :
    m7bblo_03b_evBoxOk 4 ⟨335, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_9 :
    m7bblo_03b_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_10 :
    m7bblo_03b_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_11 :
    m7bblo_03b_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_12 :
    m7bblo_03b_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_13 :
    m7bblo_03b_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_14 :
    m7bblo_03b_evBoxOk 4 ⟨342, 343, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_15 :
    m7bblo_03b_evBoxOk 4 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_16 :
    m7bblo_03b_evBoxOk 4 ⟨344, 345, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_17 :
    m7bblo_03b_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_18 :
    m7bblo_03b_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_19 :
    m7bblo_03b_evBoxOk 4 ⟨692, 693, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_20 :
    m7bblo_03b_evBoxOk 4 ⟨693, 694, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_21 :
    m7bblo_03b_evBoxOk 4 ⟨694, 695, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_22 :
    m7bblo_03b_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_23 :
    m7bblo_03b_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_24 :
    m7bblo_03b_evBoxOk 4 ⟨697, 699, 128, 22, 8, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_25 :
    m7bblo_03b_evBoxOk 4 ⟨699, 701, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_26 :
    m7bblo_03b_evBoxOk 4 ⟨701, 703, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_27 :
    m7bblo_03b_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_28 :
    m7bblo_03b_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_29 :
    m7bblo_03b_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_30 :
    m7bblo_03b_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_31 :
    m7bblo_03b_evBoxOk 4 ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_32 :
    m7bblo_03b_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_33 :
    m7bblo_03b_evBoxOk 4 ⟨715, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_34 :
    m7bblo_03b_evBoxOk 4 ⟨717, 719, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_35 :
    m7bblo_03b_evBoxOk 4 ⟨719, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_36 :
    m7bblo_03b_evBoxOk 4 ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_37 :
    m7bblo_03b_evBoxOk 4 ⟨727, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_38 :
    m7bblo_03b_evBoxOk 4 ⟨731, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_39 :
    m7bblo_03b_evBoxOk 4 ⟨735, 739, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_40 :
    m7bblo_03b_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_41 :
    m7bblo_03b_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_42 :
    m7bblo_03b_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_43 :
    m7bblo_03b_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_44 :
    m7bblo_03b_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_45 :
    m7bblo_03b_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_46 :
    m7bblo_03b_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_47 :
    m7bblo_03b_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_48 :
    m7bblo_03b_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_49 :
    m7bblo_03b_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_50 :
    m7bblo_03b_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_51 :
    m7bblo_03b_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_52 :
    m7bblo_03b_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_53 :
    m7bblo_03b_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_54 :
    m7bblo_03b_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_55 :
    m7bblo_03b_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_56 :
    m7bblo_03b_evBoxOk 4 ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_57 :
    m7bblo_03b_evBoxOk 4 ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_58 :
    m7bblo_03b_evBoxOk 4 ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_59 :
    m7bblo_03b_evBoxOk 4 ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_60 :
    m7bblo_03b_evBoxOk 4 ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_61 :
    m7bblo_03b_evBoxOk 4 ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_62 :
    m7bblo_03b_evBoxOk 4 ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_63 :
    m7bblo_03b_evBoxOk 4 ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_64 :
    m7bblo_03b_evBoxOk 4 ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_65 :
    m7bblo_03b_evBoxOk 4 ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_66 :
    m7bblo_03b_evBoxOk 4 ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_67 :
    m7bblo_03b_evBoxOk 4 ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_68 :
    m7bblo_03b_evBoxOk 4 ⟨851, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_69 :
    m7bblo_03b_evBoxOk 4 ⟨855, 859, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_70 :
    m7bblo_03b_evBoxOk 4 ⟨859, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_71 :
    m7bblo_03b_evBoxOk 4 ⟨863, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_72 :
    m7bblo_03b_evBoxOk 4 ⟨867, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_73 :
    m7bblo_03b_evBoxOk 4 ⟨871, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_74 :
    m7bblo_03b_evBoxOk 4 ⟨875, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_75 :
    m7bblo_03b_evBoxOk 4 ⟨879, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_76 :
    m7bblo_03b_evBoxOk 4 ⟨883, 887, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_77 :
    m7bblo_03b_evBoxOk 4 ⟨887, 891, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_78 :
    m7bblo_03b_evBoxOk 4 ⟨891, 893, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_79 :
    m7bblo_03b_evBoxOk 4 ⟨893, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_80 :
    m7bblo_03b_evBoxOk 4 ⟨895, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_81 :
    m7bblo_03b_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_82 :
    m7bblo_03b_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_83 :
    m7bblo_03b_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_84 :
    m7bblo_03b_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_85 :
    m7bblo_03b_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_86 :
    m7bblo_03b_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_87 :
    m7bblo_03b_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_88 :
    m7bblo_03b_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_89 :
    m7bblo_03b_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_90 :
    m7bblo_03b_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_91 :
    m7bblo_03b_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_92 :
    m7bblo_03b_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_93 :
    m7bblo_03b_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_94 :
    m7bblo_03b_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_95 :
    m7bblo_03b_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_96 :
    m7bblo_03b_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_97 :
    m7bblo_03b_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_98 :
    m7bblo_03b_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_99 :
    m7bblo_03b_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_100 :
    m7bblo_03b_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_101 :
    m7bblo_03b_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_102 :
    m7bblo_03b_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_103 :
    m7bblo_03b_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_104 :
    m7bblo_03b_evBoxOk 4 ⟨943, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_105 :
    m7bblo_03b_evBoxOk 4 ⟨945, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_106 :
    m7bblo_03b_evBoxOk 4 ⟨947, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_107 :
    m7bblo_03b_evBoxOk 4 ⟨949, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_108 :
    m7bblo_03b_evBoxOk 4 ⟨951, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_109 :
    m7bblo_03b_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_110 :
    m7bblo_03b_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_111 :
    m7bblo_03b_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_112 :
    m7bblo_03b_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_113 :
    m7bblo_03b_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_114 :
    m7bblo_03b_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_115 :
    m7bblo_03b_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_116 :
    m7bblo_03b_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_117 :
    m7bblo_03b_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_118 :
    m7bblo_03b_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_119 :
    m7bblo_03b_evBoxOk 4 ⟨973, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_120 :
    m7bblo_03b_evBoxOk 4 ⟨975, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_121 :
    m7bblo_03b_evBoxOk 4 ⟨977, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_122 :
    m7bblo_03b_evBoxOk 4 ⟨979, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_123 :
    m7bblo_03b_evBoxOk 4 ⟨981, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_124 :
    m7bblo_03b_evBoxOk 4 ⟨983, 987, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_125 :
    m7bblo_03b_evBoxOk 4 ⟨987, 991, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_126 :
    m7bblo_03b_evBoxOk 4 ⟨991, 995, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_127 :
    m7bblo_03b_evBoxOk 4 ⟨995, 999, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_128 :
    m7bblo_03b_evBoxOk 4 ⟨999, 1003, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_129 :
    m7bblo_03b_evBoxOk 4 ⟨1003, 1007, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_130 :
    m7bblo_03b_evBoxOk 4 ⟨1007, 1011, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_131 :
    m7bblo_03b_evBoxOk 4 ⟨1011, 1015, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_132 :
    m7bblo_03b_evBoxOk 4 ⟨1015, 1019, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_133 :
    m7bblo_03b_evBoxOk 4 ⟨1019, 1023, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_134 :
    m7bblo_03b_evBoxOk 4 ⟨1023, 1027, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_135 :
    m7bblo_03b_evBoxOk 4 ⟨1027, 1031, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_136 :
    m7bblo_03b_evBoxOk 4 ⟨1031, 1035, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_137 :
    m7bblo_03b_evBoxOk 4 ⟨1035, 1039, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_138 :
    m7bblo_03b_evBoxOk 4 ⟨1039, 1043, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_139 :
    m7bblo_03b_evBoxOk 4 ⟨1043, 1047, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_140 :
    m7bblo_03b_evBoxOk 4 ⟨1047, 1051, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_141 :
    m7bblo_03b_evBoxOk 4 ⟨1051, 1055, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_142 :
    m7bblo_03b_evBoxOk 4 ⟨1055, 1059, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_143 :
    m7bblo_03b_evBoxOk 4 ⟨1059, 1063, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_144 :
    m7bblo_03b_evBoxOk 4 ⟨1063, 1067, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_145 :
    m7bblo_03b_evBoxOk 4 ⟨1067, 1071, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_146 :
    m7bblo_03b_evBoxOk 4 ⟨1071, 1075, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_147 :
    m7bblo_03b_evBoxOk 4 ⟨1075, 1079, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_148 :
    m7bblo_03b_evBoxOk 4 ⟨1079, 1083, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_149 :
    m7bblo_03b_evBoxOk 4 ⟨1083, 1087, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_150 :
    m7bblo_03b_evBoxOk 4 ⟨1087, 1091, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_151 :
    m7bblo_03b_evBoxOk 4 ⟨1091, 1095, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_152 :
    m7bblo_03b_evBoxOk 4 ⟨1095, 1099, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_153 :
    m7bblo_03b_evBoxOk 4 ⟨1099, 1103, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_154 :
    m7bblo_03b_evBoxOk 4 ⟨1103, 1107, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_155 :
    m7bblo_03b_evBoxOk 4 ⟨1107, 1111, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_156 :
    m7bblo_03b_evBoxOk 4 ⟨1111, 1115, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_157 :
    m7bblo_03b_evBoxOk 4 ⟨1115, 1119, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_158 :
    m7bblo_03b_evBoxOk 4 ⟨1119, 1123, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_159 :
    m7bblo_03b_evBoxOk 4 ⟨1123, 1127, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_160 :
    m7bblo_03b_evBoxOk 4 ⟨1127, 1131, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_161 :
    m7bblo_03b_evBoxOk 4 ⟨1131, 1135, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_162 :
    m7bblo_03b_evBoxOk 4 ⟨1135, 1139, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_163 :
    m7bblo_03b_evBoxOk 4 ⟨1139, 1143, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_164 :
    m7bblo_03b_evBoxOk 4 ⟨1143, 1147, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_165 :
    m7bblo_03b_evBoxOk 4 ⟨1147, 1151, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_166 :
    m7bblo_03b_evBoxOk 4 ⟨1151, 1155, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_167 :
    m7bblo_03b_evBoxOk 4 ⟨1155, 1159, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_168 :
    m7bblo_03b_evBoxOk 4 ⟨1159, 1163, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_169 :
    m7bblo_03b_evBoxOk 4 ⟨1163, 1167, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_170 :
    m7bblo_03b_evBoxOk 4 ⟨1167, 1171, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_171 :
    m7bblo_03b_evBoxOk 4 ⟨1171, 1175, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_172 :
    m7bblo_03b_evBoxOk 4 ⟨1175, 1179, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_173 :
    m7bblo_03b_evBoxOk 4 ⟨1179, 1183, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_174 :
    m7bblo_03b_evBoxOk 4 ⟨1183, 1187, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_175 :
    m7bblo_03b_evBoxOk 4 ⟨1187, 1191, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_176 :
    m7bblo_03b_evBoxOk 4 ⟨1191, 1195, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_177 :
    m7bblo_03b_evBoxOk 4 ⟨1195, 1199, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_178 :
    m7bblo_03b_evBoxOk 4 ⟨1199, 1203, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_179 :
    m7bblo_03b_evBoxOk 4 ⟨1203, 1207, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_180 :
    m7bblo_03b_evBoxOk 4 ⟨1207, 1211, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_181 :
    m7bblo_03b_evBoxOk 4 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_182 :
    m7bblo_03b_evBoxOk 4 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_183 :
    m7bblo_03b_evBoxOk 4 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_184 :
    m7bblo_03b_evBoxOk 4 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_185 :
    m7bblo_03b_evBoxOk 4 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_186 :
    m7bblo_03b_evBoxOk 4 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_187 :
    m7bblo_03b_evBoxOk 4 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_188 :
    m7bblo_03b_evBoxOk 4 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_189 :
    m7bblo_03b_evBoxOk 4 ⟨1227, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_190 :
    m7bblo_03b_evBoxOk 4 ⟨1229, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_191 :
    m7bblo_03b_evBoxOk 4 ⟨1231, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_192 :
    m7bblo_03b_evBoxOk 4 ⟨1233, 1235, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_193 :
    m7bblo_03b_evBoxOk 4 ⟨1235, 1237, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_194 :
    m7bblo_03b_evBoxOk 4 ⟨1237, 1239, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_195 :
    m7bblo_03b_evBoxOk 4 ⟨1239, 1241, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_196 :
    m7bblo_03b_evBoxOk 4 ⟨1241, 1243, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_197 :
    m7bblo_03b_evBoxOk 4 ⟨1243, 1245, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_198 :
    m7bblo_03b_evBoxOk 4 ⟨1245, 1247, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_199 :
    m7bblo_03b_evBoxOk 4 ⟨1247, 1249, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_200 :
    m7bblo_03b_evBoxOk 4 ⟨1249, 1251, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_201 :
    m7bblo_03b_evBoxOk 4 ⟨1251, 1253, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_202 :
    m7bblo_03b_evBoxOk 4 ⟨1253, 1255, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_203 :
    m7bblo_03b_evBoxOk 4 ⟨1255, 1257, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_204 :
    m7bblo_03b_evBoxOk 4 ⟨1257, 1259, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_205 :
    m7bblo_03b_evBoxOk 4 ⟨1259, 1261, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_206 :
    m7bblo_03b_evBoxOk 4 ⟨1261, 1263, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_207 :
    m7bblo_03b_evBoxOk 4 ⟨1263, 1265, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_208 :
    m7bblo_03b_evBoxOk 4 ⟨1265, 1267, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_209 :
    m7bblo_03b_evBoxOk 4 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_210 :
    m7bblo_03b_evBoxOk 4 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_211 :
    m7bblo_03b_evBoxOk 4 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_212 :
    m7bblo_03b_evBoxOk 4 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_213 :
    m7bblo_03b_evBoxOk 4 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_214 :
    m7bblo_03b_evBoxOk 4 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_215 :
    m7bblo_03b_evBoxOk 4 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_216 :
    m7bblo_03b_evBoxOk 4 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_217 :
    m7bblo_03b_evBoxOk 4 ⟨1283, 1287, 128, 19, 8, 2⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_218 :
    m7bblo_03b_evBoxOk 4 ⟨1287, 1291, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_219 :
    m7bblo_03b_evBoxOk 4 ⟨1291, 1295, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_220 :
    m7bblo_03b_evBoxOk 4 ⟨1295, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_221 :
    m7bblo_03b_evBoxOk 4 ⟨1299, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_222 :
    m7bblo_03b_evBoxOk 4 ⟨1303, 1307, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_223 :
    m7bblo_03b_evBoxOk 4 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_224 :
    m7bblo_03b_evBoxOk 4 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_225 :
    m7bblo_03b_evBoxOk 4 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_226 :
    m7bblo_03b_evBoxOk 4 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_227 :
    m7bblo_03b_evBoxOk 4 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_228 :
    m7bblo_03b_evBoxOk 4 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_229 :
    m7bblo_03b_evBoxOk 4 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_230 :
    m7bblo_03b_evBoxOk 4 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_231 :
    m7bblo_03b_evBoxOk 4 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_232 :
    m7bblo_03b_evBoxOk 4 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_233 :
    m7bblo_03b_evBoxOk 4 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_234 :
    m7bblo_03b_evBoxOk 4 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_235 :
    m7bblo_03b_evBoxOk 4 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_236 :
    m7bblo_03b_evBoxOk 4 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_237 :
    m7bblo_03b_evBoxOk 4 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_238 :
    m7bblo_03b_evBoxOk 4 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_239 :
    m7bblo_03b_evBoxOk 4 ⟨1371, 1379, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_240 :
    m7bblo_03b_evBoxOk 4 ⟨1379, 1387, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_241 :
    m7bblo_03b_evBoxOk 4 ⟨1387, 1395, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_242 :
    m7bblo_03b_evBoxOk 4 ⟨1395, 1403, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_243 :
    m7bblo_03b_evBoxOk 4 ⟨1403, 1411, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_244 :
    m7bblo_03b_evBoxOk 4 ⟨1411, 1419, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_245 :
    m7bblo_03b_evBoxOk 4 ⟨1419, 1427, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_246 :
    m7bblo_03b_evBoxOk 4 ⟨1427, 1435, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_247 :
    m7bblo_03b_evBoxOk 4 ⟨1435, 1443, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_248 :
    m7bblo_03b_evBoxOk 4 ⟨1443, 1451, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_249 :
    m7bblo_03b_evBoxOk 4 ⟨1451, 1459, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_250 :
    m7bblo_03b_evBoxOk 4 ⟨1459, 1467, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_251 :
    m7bblo_03b_evBoxOk 4 ⟨1467, 1475, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_252 :
    m7bblo_03b_evBoxOk 4 ⟨1475, 1483, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_253 :
    m7bblo_03b_evBoxOk 4 ⟨1483, 1491, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_254 :
    m7bblo_03b_evBoxOk 4 ⟨1491, 1499, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_255 :
    m7bblo_03b_evBoxOk 4 ⟨1499, 1507, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_256 :
    m7bblo_03b_evBoxOk 4 ⟨1507, 1515, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_257 :
    m7bblo_03b_evBoxOk 4 ⟨1515, 1523, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_258 :
    m7bblo_03b_evBoxOk 4 ⟨1523, 1539, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_259 :
    m7bblo_03b_evBoxOk 4 ⟨1539, 1555, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_260 :
    m7bblo_03b_evBoxOk 4 ⟨1555, 1571, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_261 :
    m7bblo_03b_evBoxOk 4 ⟨1571, 1587, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_262 :
    m7bblo_03b_evBoxOk 4 ⟨1587, 1603, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_263 :
    m7bblo_03b_evBoxOk 4 ⟨1603, 1619, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_264 :
    m7bblo_03b_evBoxOk 4 ⟨1619, 1635, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_265 :
    m7bblo_03b_evBoxOk 4 ⟨1635, 1651, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_266 :
    m7bblo_03b_evBoxOk 4 ⟨1651, 1667, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_267 :
    m7bblo_03b_evBoxOk 4 ⟨1667, 1683, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_268 :
    m7bblo_03b_evBoxOk 4 ⟨1683, 1699, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_269 :
    m7bblo_03b_evBoxOk 4 ⟨1699, 1715, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_270 :
    m7bblo_03b_evBoxOk 4 ⟨1715, 1731, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_271 :
    m7bblo_03b_evBoxOk 4 ⟨1731, 1747, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_272 :
    m7bblo_03b_evBoxOk 4 ⟨1747, 1763, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_273 :
    m7bblo_03b_evBoxOk 4 ⟨1763, 1779, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_274 :
    m7bblo_03b_evBoxOk 4 ⟨1779, 1795, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_275 :
    m7bblo_03b_evBoxOk 4 ⟨1795, 1811, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_276 :
    m7bblo_03b_evBoxOk 4 ⟨1811, 1843, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_277 :
    m7bblo_03b_evBoxOk 4 ⟨1843, 1875, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_278 :
    m7bblo_03b_evBoxOk 4 ⟨1875, 1907, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_279 :
    m7bblo_03b_evBoxOk 4 ⟨1907, 1939, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_280 :
    m7bblo_03b_evBoxOk 4 ⟨1939, 1971, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_281 :
    m7bblo_03b_evBoxOk 4 ⟨1971, 2003, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_282 :
    m7bblo_03b_evBoxOk 4 ⟨2003, 2035, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_283 :
    m7bblo_03b_evBoxOk 4 ⟨2035, 2067, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_284 :
    m7bblo_03b_evBoxOk 4 ⟨2067, 2099, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_285 :
    m7bblo_03b_evBoxOk 4 ⟨2099, 2131, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_286 :
    m7bblo_03b_evBoxOk 4 ⟨2131, 2163, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_287 :
    m7bblo_03b_evBoxOk 4 ⟨2163, 2195, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_288 :
    m7bblo_03b_evBoxOk 4 ⟨2195, 2227, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_289 :
    m7bblo_03b_evBoxOk 4 ⟨2227, 2259, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_290 :
    m7bblo_03b_evBoxOk 4 ⟨2259, 2291, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_291 :
    m7bblo_03b_evBoxOk 4 ⟨2291, 2323, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_292 :
    m7bblo_03b_evBoxOk 4 ⟨2323, 2355, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_293 :
    m7bblo_03b_evBoxOk 4 ⟨2355, 2419, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_294 :
    m7bblo_03b_evBoxOk 4 ⟨2419, 2483, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_295 :
    m7bblo_03b_evBoxOk 4 ⟨2483, 2547, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_296 :
    m7bblo_03b_evBoxOk 4 ⟨2547, 2611, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_297 :
    m7bblo_03b_evBoxOk 4 ⟨2611, 2675, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_298 :
    m7bblo_03b_evBoxOk 4 ⟨2675, 2739, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_299 :
    m7bblo_03b_evBoxOk 4 ⟨2739, 2803, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_300 :
    m7bblo_03b_evBoxOk 4 ⟨2803, 2867, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_301 :
    m7bblo_03b_evBoxOk 4 ⟨2867, 2931, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_302 :
    m7bblo_03b_evBoxOk 4 ⟨2931, 2995, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_303 :
    m7bblo_03b_evBoxOk 4 ⟨2995, 3059, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_304 :
    m7bblo_03b_evBoxOk 4 ⟨3059, 3123, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_305 :
    m7bblo_03b_evBoxOk 4 ⟨3123, 3187, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_306 :
    m7bblo_03b_evBoxOk 4 ⟨3187, 3251, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_307 :
    m7bblo_03b_evBoxOk 4 ⟨3251, 3315, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_308 :
    m7bblo_03b_evBoxOk 4 ⟨3315, 3379, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_309 :
    m7bblo_03b_evBoxOk 4 ⟨3379, 3443, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_310 :
    m7bblo_03b_evBoxOk 4 ⟨3443, 3507, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_311 :
    m7bblo_03b_evBoxOk 4 ⟨3507, 3635, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_312 :
    m7bblo_03b_evBoxOk 4 ⟨3635, 3763, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_313 :
    m7bblo_03b_evBoxOk 4 ⟨3763, 3891, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_314 :
    m7bblo_03b_evBoxOk 4 ⟨3891, 4019, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_315 :
    m7bblo_03b_evBoxOk 4 ⟨4019, 4147, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_316 :
    m7bblo_03b_evBoxOk 4 ⟨4147, 4275, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_317 :
    m7bblo_03b_evBoxOk 4 ⟨4275, 4403, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_318 :
    m7bblo_03b_evBoxOk 4 ⟨4403, 4531, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_319 :
    m7bblo_03b_evBoxOk 4 ⟨4531, 4659, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_320 :
    m7bblo_03b_evBoxOk 4 ⟨4659, 4787, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_321 :
    m7bblo_03b_evBoxOk 4 ⟨4787, 4915, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_322 :
    m7bblo_03b_evBoxOk 4 ⟨4915, 5043, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_323 :
    m7bblo_03b_evBoxOk 4 ⟨5043, 5171, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_324 :
    m7bblo_03b_evBoxOk 4 ⟨5171, 5299, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_325 :
    m7bblo_03b_evBoxOk 4 ⟨5299, 5427, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_326 :
    m7bblo_03b_evBoxOk 4 ⟨5427, 5555, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_327 :
    m7bblo_03b_evBoxOk 4 ⟨5555, 5683, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_328 :
    m7bblo_03b_evBoxOk 4 ⟨5683, 5811, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_329 :
    m7bblo_03b_evBoxOk 4 ⟨5811, 6067, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_330 :
    m7bblo_03b_evBoxOk 4 ⟨6067, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_03b_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      819 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      5 1 (m7bblo_03b_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_59 <|
  hr
private theorem m7bblo_03b_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      975 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      819 128 (m7bblo_03b_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_119 <|
  hr
private theorem m7bblo_03b_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      1207 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      975 128 (m7bblo_03b_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_179 <|
  hr
private theorem m7bblo_03b_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      1379 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      1207 128 (m7bblo_03b_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_239 <|
  hr
private theorem m7bblo_03b_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      2803 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      1379 128 (m7bblo_03b_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_299 <|
  hr
private theorem m7bblo_03b_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      2803 128 m7bblo_03b_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_03b_ev4_330 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_03b_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_03b_m11 m7bblo_03b_m12 m7bblo_03b_m22
      m7bblo_03b_m11Col m7bblo_03b_m12Col m7bblo_03b_m22Col
      m7bblo_03b_hsI m7bblo_03b_hσI m7bblo_03b_heI
      4 48 1
      5 1 m7bblo_03b_ev4_boxes = true :=
  m7bblo_03b_ev4_ok_s0 <|
  m7bblo_03b_ev4_ok_s1 <|
  m7bblo_03b_ev4_ok_s2 <|
  m7bblo_03b_ev4_ok_s3 <|
  m7bblo_03b_ev4_ok_s4 <|
  m7bblo_03b_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
