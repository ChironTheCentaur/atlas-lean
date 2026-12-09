/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbLo10aaCore

/-!
# Mixed Even Chunk 2 for `[0.5135,0.51425]x[1.35,1.351875]` (`P46-C2b-7`)

Even spins `ℓ ∈ [4..4]` for `m7bblo_10aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bblo_10aa_ev4_0 :
    m7bblo_10aa_evBoxOk 4 ⟨320, 321, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_1 :
    m7bblo_10aa_evBoxOk 4 ⟨321, 323, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_2 :
    m7bblo_10aa_evBoxOk 4 ⟨323, 325, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_3 :
    m7bblo_10aa_evBoxOk 4 ⟨325, 327, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_4 :
    m7bblo_10aa_evBoxOk 4 ⟨327, 329, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_5 :
    m7bblo_10aa_evBoxOk 4 ⟨329, 331, 64, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_6 :
    m7bblo_10aa_evBoxOk 4 ⟨331, 333, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_7 :
    m7bblo_10aa_evBoxOk 4 ⟨333, 335, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_8 :
    m7bblo_10aa_evBoxOk 4 ⟨335, 337, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_9 :
    m7bblo_10aa_evBoxOk 4 ⟨337, 338, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_10 :
    m7bblo_10aa_evBoxOk 4 ⟨338, 339, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_11 :
    m7bblo_10aa_evBoxOk 4 ⟨339, 340, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_12 :
    m7bblo_10aa_evBoxOk 4 ⟨340, 341, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_13 :
    m7bblo_10aa_evBoxOk 4 ⟨341, 342, 64, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_14 :
    m7bblo_10aa_evBoxOk 4 ⟨342, 343, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_15 :
    m7bblo_10aa_evBoxOk 4 ⟨343, 344, 64, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_16 :
    m7bblo_10aa_evBoxOk 4 ⟨688, 689, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_17 :
    m7bblo_10aa_evBoxOk 4 ⟨689, 690, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_18 :
    m7bblo_10aa_evBoxOk 4 ⟨690, 691, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_19 :
    m7bblo_10aa_evBoxOk 4 ⟨691, 692, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_20 :
    m7bblo_10aa_evBoxOk 4 ⟨692, 693, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_21 :
    m7bblo_10aa_evBoxOk 4 ⟨693, 694, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_22 :
    m7bblo_10aa_evBoxOk 4 ⟨694, 695, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_23 :
    m7bblo_10aa_evBoxOk 4 ⟨695, 696, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_24 :
    m7bblo_10aa_evBoxOk 4 ⟨696, 697, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_25 :
    m7bblo_10aa_evBoxOk 4 ⟨697, 698, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_26 :
    m7bblo_10aa_evBoxOk 4 ⟨698, 699, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_27 :
    m7bblo_10aa_evBoxOk 4 ⟨699, 701, 128, 22, 9, 2⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_28 :
    m7bblo_10aa_evBoxOk 4 ⟨701, 703, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_29 :
    m7bblo_10aa_evBoxOk 4 ⟨703, 705, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_30 :
    m7bblo_10aa_evBoxOk 4 ⟨705, 707, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_31 :
    m7bblo_10aa_evBoxOk 4 ⟨707, 709, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_32 :
    m7bblo_10aa_evBoxOk 4 ⟨709, 711, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_33 :
    m7bblo_10aa_evBoxOk 4 ⟨711, 713, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_34 :
    m7bblo_10aa_evBoxOk 4 ⟨713, 715, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_35 :
    m7bblo_10aa_evBoxOk 4 ⟨715, 717, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_36 :
    m7bblo_10aa_evBoxOk 4 ⟨717, 719, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_37 :
    m7bblo_10aa_evBoxOk 4 ⟨719, 723, 128, 22, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_38 :
    m7bblo_10aa_evBoxOk 4 ⟨723, 727, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_39 :
    m7bblo_10aa_evBoxOk 4 ⟨727, 731, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_40 :
    m7bblo_10aa_evBoxOk 4 ⟨731, 735, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_41 :
    m7bblo_10aa_evBoxOk 4 ⟨735, 739, 128, 22, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_42 :
    m7bblo_10aa_evBoxOk 4 ⟨739, 743, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_43 :
    m7bblo_10aa_evBoxOk 4 ⟨743, 747, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_44 :
    m7bblo_10aa_evBoxOk 4 ⟨747, 751, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_45 :
    m7bblo_10aa_evBoxOk 4 ⟨751, 755, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_46 :
    m7bblo_10aa_evBoxOk 4 ⟨755, 759, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_47 :
    m7bblo_10aa_evBoxOk 4 ⟨759, 763, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_48 :
    m7bblo_10aa_evBoxOk 4 ⟨763, 767, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_49 :
    m7bblo_10aa_evBoxOk 4 ⟨767, 771, 128, 22, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_50 :
    m7bblo_10aa_evBoxOk 4 ⟨771, 775, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_51 :
    m7bblo_10aa_evBoxOk 4 ⟨775, 779, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_52 :
    m7bblo_10aa_evBoxOk 4 ⟨779, 783, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_53 :
    m7bblo_10aa_evBoxOk 4 ⟨783, 787, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_54 :
    m7bblo_10aa_evBoxOk 4 ⟨787, 791, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_55 :
    m7bblo_10aa_evBoxOk 4 ⟨791, 795, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_56 :
    m7bblo_10aa_evBoxOk 4 ⟨795, 799, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_57 :
    m7bblo_10aa_evBoxOk 4 ⟨799, 803, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_58 :
    m7bblo_10aa_evBoxOk 4 ⟨803, 807, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_59 :
    m7bblo_10aa_evBoxOk 4 ⟨807, 811, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_60 :
    m7bblo_10aa_evBoxOk 4 ⟨811, 815, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_61 :
    m7bblo_10aa_evBoxOk 4 ⟨815, 819, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_62 :
    m7bblo_10aa_evBoxOk 4 ⟨819, 823, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_63 :
    m7bblo_10aa_evBoxOk 4 ⟨823, 827, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_64 :
    m7bblo_10aa_evBoxOk 4 ⟨827, 831, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_65 :
    m7bblo_10aa_evBoxOk 4 ⟨831, 835, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_66 :
    m7bblo_10aa_evBoxOk 4 ⟨835, 839, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_67 :
    m7bblo_10aa_evBoxOk 4 ⟨839, 843, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_68 :
    m7bblo_10aa_evBoxOk 4 ⟨843, 847, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_69 :
    m7bblo_10aa_evBoxOk 4 ⟨847, 851, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_70 :
    m7bblo_10aa_evBoxOk 4 ⟨851, 855, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_71 :
    m7bblo_10aa_evBoxOk 4 ⟨855, 859, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_72 :
    m7bblo_10aa_evBoxOk 4 ⟨859, 863, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_73 :
    m7bblo_10aa_evBoxOk 4 ⟨863, 867, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_74 :
    m7bblo_10aa_evBoxOk 4 ⟨867, 871, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_75 :
    m7bblo_10aa_evBoxOk 4 ⟨871, 875, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_76 :
    m7bblo_10aa_evBoxOk 4 ⟨875, 879, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_77 :
    m7bblo_10aa_evBoxOk 4 ⟨879, 883, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_78 :
    m7bblo_10aa_evBoxOk 4 ⟨883, 887, 128, 21, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_79 :
    m7bblo_10aa_evBoxOk 4 ⟨887, 889, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_80 :
    m7bblo_10aa_evBoxOk 4 ⟨889, 891, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_81 :
    m7bblo_10aa_evBoxOk 4 ⟨891, 893, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_82 :
    m7bblo_10aa_evBoxOk 4 ⟨893, 895, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_83 :
    m7bblo_10aa_evBoxOk 4 ⟨895, 897, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_84 :
    m7bblo_10aa_evBoxOk 4 ⟨897, 899, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_85 :
    m7bblo_10aa_evBoxOk 4 ⟨899, 901, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_86 :
    m7bblo_10aa_evBoxOk 4 ⟨901, 903, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_87 :
    m7bblo_10aa_evBoxOk 4 ⟨903, 905, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_88 :
    m7bblo_10aa_evBoxOk 4 ⟨905, 907, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_89 :
    m7bblo_10aa_evBoxOk 4 ⟨907, 909, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_90 :
    m7bblo_10aa_evBoxOk 4 ⟨909, 911, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_91 :
    m7bblo_10aa_evBoxOk 4 ⟨911, 913, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_92 :
    m7bblo_10aa_evBoxOk 4 ⟨913, 915, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_93 :
    m7bblo_10aa_evBoxOk 4 ⟨915, 917, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_94 :
    m7bblo_10aa_evBoxOk 4 ⟨917, 919, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_95 :
    m7bblo_10aa_evBoxOk 4 ⟨919, 921, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_96 :
    m7bblo_10aa_evBoxOk 4 ⟨921, 923, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_97 :
    m7bblo_10aa_evBoxOk 4 ⟨923, 925, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_98 :
    m7bblo_10aa_evBoxOk 4 ⟨925, 927, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_99 :
    m7bblo_10aa_evBoxOk 4 ⟨927, 929, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_100 :
    m7bblo_10aa_evBoxOk 4 ⟨929, 931, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_101 :
    m7bblo_10aa_evBoxOk 4 ⟨931, 933, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_102 :
    m7bblo_10aa_evBoxOk 4 ⟨933, 935, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_103 :
    m7bblo_10aa_evBoxOk 4 ⟨935, 937, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_104 :
    m7bblo_10aa_evBoxOk 4 ⟨937, 939, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_105 :
    m7bblo_10aa_evBoxOk 4 ⟨939, 941, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_106 :
    m7bblo_10aa_evBoxOk 4 ⟨941, 943, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_107 :
    m7bblo_10aa_evBoxOk 4 ⟨943, 945, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_108 :
    m7bblo_10aa_evBoxOk 4 ⟨945, 947, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_109 :
    m7bblo_10aa_evBoxOk 4 ⟨947, 949, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_110 :
    m7bblo_10aa_evBoxOk 4 ⟨949, 951, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_111 :
    m7bblo_10aa_evBoxOk 4 ⟨951, 953, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_112 :
    m7bblo_10aa_evBoxOk 4 ⟨953, 955, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_113 :
    m7bblo_10aa_evBoxOk 4 ⟨955, 957, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_114 :
    m7bblo_10aa_evBoxOk 4 ⟨957, 959, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_115 :
    m7bblo_10aa_evBoxOk 4 ⟨959, 961, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_116 :
    m7bblo_10aa_evBoxOk 4 ⟨961, 963, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_117 :
    m7bblo_10aa_evBoxOk 4 ⟨963, 965, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_118 :
    m7bblo_10aa_evBoxOk 4 ⟨965, 967, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_119 :
    m7bblo_10aa_evBoxOk 4 ⟨967, 969, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_120 :
    m7bblo_10aa_evBoxOk 4 ⟨969, 971, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_121 :
    m7bblo_10aa_evBoxOk 4 ⟨971, 973, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_122 :
    m7bblo_10aa_evBoxOk 4 ⟨973, 975, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_123 :
    m7bblo_10aa_evBoxOk 4 ⟨975, 977, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_124 :
    m7bblo_10aa_evBoxOk 4 ⟨977, 979, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_125 :
    m7bblo_10aa_evBoxOk 4 ⟨979, 981, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_126 :
    m7bblo_10aa_evBoxOk 4 ⟨981, 983, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_127 :
    m7bblo_10aa_evBoxOk 4 ⟨983, 985, 128, 21, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_128 :
    m7bblo_10aa_evBoxOk 4 ⟨985, 989, 128, 21, 7, 2⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_129 :
    m7bblo_10aa_evBoxOk 4 ⟨989, 993, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_130 :
    m7bblo_10aa_evBoxOk 4 ⟨993, 997, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_131 :
    m7bblo_10aa_evBoxOk 4 ⟨997, 1001, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_132 :
    m7bblo_10aa_evBoxOk 4 ⟨1001, 1005, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_133 :
    m7bblo_10aa_evBoxOk 4 ⟨1005, 1009, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_134 :
    m7bblo_10aa_evBoxOk 4 ⟨1009, 1013, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_135 :
    m7bblo_10aa_evBoxOk 4 ⟨1013, 1017, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_136 :
    m7bblo_10aa_evBoxOk 4 ⟨1017, 1021, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_137 :
    m7bblo_10aa_evBoxOk 4 ⟨1021, 1025, 128, 21, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_138 :
    m7bblo_10aa_evBoxOk 4 ⟨1025, 1029, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_139 :
    m7bblo_10aa_evBoxOk 4 ⟨1029, 1033, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_140 :
    m7bblo_10aa_evBoxOk 4 ⟨1033, 1037, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_141 :
    m7bblo_10aa_evBoxOk 4 ⟨1037, 1041, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_142 :
    m7bblo_10aa_evBoxOk 4 ⟨1041, 1045, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_143 :
    m7bblo_10aa_evBoxOk 4 ⟨1045, 1049, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_144 :
    m7bblo_10aa_evBoxOk 4 ⟨1049, 1053, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_145 :
    m7bblo_10aa_evBoxOk 4 ⟨1053, 1057, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_146 :
    m7bblo_10aa_evBoxOk 4 ⟨1057, 1061, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_147 :
    m7bblo_10aa_evBoxOk 4 ⟨1061, 1065, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_148 :
    m7bblo_10aa_evBoxOk 4 ⟨1065, 1069, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_149 :
    m7bblo_10aa_evBoxOk 4 ⟨1069, 1073, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_150 :
    m7bblo_10aa_evBoxOk 4 ⟨1073, 1077, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_151 :
    m7bblo_10aa_evBoxOk 4 ⟨1077, 1081, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_152 :
    m7bblo_10aa_evBoxOk 4 ⟨1081, 1085, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_153 :
    m7bblo_10aa_evBoxOk 4 ⟨1085, 1089, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_154 :
    m7bblo_10aa_evBoxOk 4 ⟨1089, 1093, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_155 :
    m7bblo_10aa_evBoxOk 4 ⟨1093, 1097, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_156 :
    m7bblo_10aa_evBoxOk 4 ⟨1097, 1101, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_157 :
    m7bblo_10aa_evBoxOk 4 ⟨1101, 1105, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_158 :
    m7bblo_10aa_evBoxOk 4 ⟨1105, 1109, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_159 :
    m7bblo_10aa_evBoxOk 4 ⟨1109, 1113, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_160 :
    m7bblo_10aa_evBoxOk 4 ⟨1113, 1117, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_161 :
    m7bblo_10aa_evBoxOk 4 ⟨1117, 1121, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_162 :
    m7bblo_10aa_evBoxOk 4 ⟨1121, 1125, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_163 :
    m7bblo_10aa_evBoxOk 4 ⟨1125, 1129, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_164 :
    m7bblo_10aa_evBoxOk 4 ⟨1129, 1133, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_165 :
    m7bblo_10aa_evBoxOk 4 ⟨1133, 1137, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_166 :
    m7bblo_10aa_evBoxOk 4 ⟨1137, 1141, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_167 :
    m7bblo_10aa_evBoxOk 4 ⟨1141, 1145, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_168 :
    m7bblo_10aa_evBoxOk 4 ⟨1145, 1149, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_169 :
    m7bblo_10aa_evBoxOk 4 ⟨1149, 1153, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_170 :
    m7bblo_10aa_evBoxOk 4 ⟨1153, 1157, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_171 :
    m7bblo_10aa_evBoxOk 4 ⟨1157, 1161, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_172 :
    m7bblo_10aa_evBoxOk 4 ⟨1161, 1165, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_173 :
    m7bblo_10aa_evBoxOk 4 ⟨1165, 1169, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_174 :
    m7bblo_10aa_evBoxOk 4 ⟨1169, 1173, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_175 :
    m7bblo_10aa_evBoxOk 4 ⟨1173, 1177, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_176 :
    m7bblo_10aa_evBoxOk 4 ⟨1177, 1181, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_177 :
    m7bblo_10aa_evBoxOk 4 ⟨1181, 1185, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_178 :
    m7bblo_10aa_evBoxOk 4 ⟨1185, 1189, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_179 :
    m7bblo_10aa_evBoxOk 4 ⟨1189, 1193, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_180 :
    m7bblo_10aa_evBoxOk 4 ⟨1193, 1197, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_181 :
    m7bblo_10aa_evBoxOk 4 ⟨1197, 1201, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_182 :
    m7bblo_10aa_evBoxOk 4 ⟨1201, 1205, 128, 20, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_183 :
    m7bblo_10aa_evBoxOk 4 ⟨1205, 1207, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_184 :
    m7bblo_10aa_evBoxOk 4 ⟨1207, 1209, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_185 :
    m7bblo_10aa_evBoxOk 4 ⟨1209, 1211, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_186 :
    m7bblo_10aa_evBoxOk 4 ⟨1211, 1213, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_187 :
    m7bblo_10aa_evBoxOk 4 ⟨1213, 1215, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_188 :
    m7bblo_10aa_evBoxOk 4 ⟨1215, 1217, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_189 :
    m7bblo_10aa_evBoxOk 4 ⟨1217, 1219, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_190 :
    m7bblo_10aa_evBoxOk 4 ⟨1219, 1221, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_191 :
    m7bblo_10aa_evBoxOk 4 ⟨1221, 1223, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_192 :
    m7bblo_10aa_evBoxOk 4 ⟨1223, 1225, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_193 :
    m7bblo_10aa_evBoxOk 4 ⟨1225, 1227, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_194 :
    m7bblo_10aa_evBoxOk 4 ⟨1227, 1229, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_195 :
    m7bblo_10aa_evBoxOk 4 ⟨1229, 1231, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_196 :
    m7bblo_10aa_evBoxOk 4 ⟨1231, 1233, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_197 :
    m7bblo_10aa_evBoxOk 4 ⟨1233, 1235, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_198 :
    m7bblo_10aa_evBoxOk 4 ⟨1235, 1237, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_199 :
    m7bblo_10aa_evBoxOk 4 ⟨1237, 1239, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_200 :
    m7bblo_10aa_evBoxOk 4 ⟨1239, 1241, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_201 :
    m7bblo_10aa_evBoxOk 4 ⟨1241, 1243, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_202 :
    m7bblo_10aa_evBoxOk 4 ⟨1243, 1245, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_203 :
    m7bblo_10aa_evBoxOk 4 ⟨1245, 1247, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_204 :
    m7bblo_10aa_evBoxOk 4 ⟨1247, 1249, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_205 :
    m7bblo_10aa_evBoxOk 4 ⟨1249, 1251, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_206 :
    m7bblo_10aa_evBoxOk 4 ⟨1251, 1253, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_207 :
    m7bblo_10aa_evBoxOk 4 ⟨1253, 1255, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_208 :
    m7bblo_10aa_evBoxOk 4 ⟨1255, 1257, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_209 :
    m7bblo_10aa_evBoxOk 4 ⟨1257, 1259, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_210 :
    m7bblo_10aa_evBoxOk 4 ⟨1259, 1261, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_211 :
    m7bblo_10aa_evBoxOk 4 ⟨1261, 1263, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_212 :
    m7bblo_10aa_evBoxOk 4 ⟨1263, 1265, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_213 :
    m7bblo_10aa_evBoxOk 4 ⟨1265, 1267, 128, 20, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_214 :
    m7bblo_10aa_evBoxOk 4 ⟨1267, 1269, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_215 :
    m7bblo_10aa_evBoxOk 4 ⟨1269, 1271, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_216 :
    m7bblo_10aa_evBoxOk 4 ⟨1271, 1273, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_217 :
    m7bblo_10aa_evBoxOk 4 ⟨1273, 1275, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_218 :
    m7bblo_10aa_evBoxOk 4 ⟨1275, 1277, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_219 :
    m7bblo_10aa_evBoxOk 4 ⟨1277, 1279, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_220 :
    m7bblo_10aa_evBoxOk 4 ⟨1279, 1281, 128, 20, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_221 :
    m7bblo_10aa_evBoxOk 4 ⟨1281, 1283, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_222 :
    m7bblo_10aa_evBoxOk 4 ⟨1283, 1285, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_223 :
    m7bblo_10aa_evBoxOk 4 ⟨1285, 1287, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_224 :
    m7bblo_10aa_evBoxOk 4 ⟨1287, 1289, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_225 :
    m7bblo_10aa_evBoxOk 4 ⟨1289, 1291, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_226 :
    m7bblo_10aa_evBoxOk 4 ⟨1291, 1295, 128, 19, 7, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_227 :
    m7bblo_10aa_evBoxOk 4 ⟨1295, 1299, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_228 :
    m7bblo_10aa_evBoxOk 4 ⟨1299, 1303, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_229 :
    m7bblo_10aa_evBoxOk 4 ⟨1303, 1307, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_230 :
    m7bblo_10aa_evBoxOk 4 ⟨1307, 1311, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_231 :
    m7bblo_10aa_evBoxOk 4 ⟨1311, 1315, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_232 :
    m7bblo_10aa_evBoxOk 4 ⟨1315, 1319, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_233 :
    m7bblo_10aa_evBoxOk 4 ⟨1319, 1323, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_234 :
    m7bblo_10aa_evBoxOk 4 ⟨1323, 1327, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_235 :
    m7bblo_10aa_evBoxOk 4 ⟨1327, 1331, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_236 :
    m7bblo_10aa_evBoxOk 4 ⟨1331, 1335, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_237 :
    m7bblo_10aa_evBoxOk 4 ⟨1335, 1339, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_238 :
    m7bblo_10aa_evBoxOk 4 ⟨1339, 1343, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_239 :
    m7bblo_10aa_evBoxOk 4 ⟨1343, 1347, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_240 :
    m7bblo_10aa_evBoxOk 4 ⟨1347, 1351, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_241 :
    m7bblo_10aa_evBoxOk 4 ⟨1351, 1355, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_242 :
    m7bblo_10aa_evBoxOk 4 ⟨1355, 1359, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_243 :
    m7bblo_10aa_evBoxOk 4 ⟨1359, 1363, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_244 :
    m7bblo_10aa_evBoxOk 4 ⟨1363, 1367, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_245 :
    m7bblo_10aa_evBoxOk 4 ⟨1367, 1371, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_246 :
    m7bblo_10aa_evBoxOk 4 ⟨1371, 1375, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_247 :
    m7bblo_10aa_evBoxOk 4 ⟨1375, 1383, 128, 19, 6, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_248 :
    m7bblo_10aa_evBoxOk 4 ⟨1383, 1391, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_249 :
    m7bblo_10aa_evBoxOk 4 ⟨1391, 1399, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_250 :
    m7bblo_10aa_evBoxOk 4 ⟨1399, 1407, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_251 :
    m7bblo_10aa_evBoxOk 4 ⟨1407, 1415, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_252 :
    m7bblo_10aa_evBoxOk 4 ⟨1415, 1423, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_253 :
    m7bblo_10aa_evBoxOk 4 ⟨1423, 1431, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_254 :
    m7bblo_10aa_evBoxOk 4 ⟨1431, 1439, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_255 :
    m7bblo_10aa_evBoxOk 4 ⟨1439, 1447, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_256 :
    m7bblo_10aa_evBoxOk 4 ⟨1447, 1455, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_257 :
    m7bblo_10aa_evBoxOk 4 ⟨1455, 1463, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_258 :
    m7bblo_10aa_evBoxOk 4 ⟨1463, 1471, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_259 :
    m7bblo_10aa_evBoxOk 4 ⟨1471, 1479, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_260 :
    m7bblo_10aa_evBoxOk 4 ⟨1479, 1487, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_261 :
    m7bblo_10aa_evBoxOk 4 ⟨1487, 1495, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_262 :
    m7bblo_10aa_evBoxOk 4 ⟨1495, 1503, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_263 :
    m7bblo_10aa_evBoxOk 4 ⟨1503, 1511, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_264 :
    m7bblo_10aa_evBoxOk 4 ⟨1511, 1519, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_265 :
    m7bblo_10aa_evBoxOk 4 ⟨1519, 1527, 128, 19, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_266 :
    m7bblo_10aa_evBoxOk 4 ⟨1527, 1543, 128, 19, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_267 :
    m7bblo_10aa_evBoxOk 4 ⟨1543, 1559, 128, 18, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_268 :
    m7bblo_10aa_evBoxOk 4 ⟨1559, 1575, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_269 :
    m7bblo_10aa_evBoxOk 4 ⟨1575, 1591, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_270 :
    m7bblo_10aa_evBoxOk 4 ⟨1591, 1607, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_271 :
    m7bblo_10aa_evBoxOk 4 ⟨1607, 1623, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_272 :
    m7bblo_10aa_evBoxOk 4 ⟨1623, 1639, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_273 :
    m7bblo_10aa_evBoxOk 4 ⟨1639, 1655, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_274 :
    m7bblo_10aa_evBoxOk 4 ⟨1655, 1671, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_275 :
    m7bblo_10aa_evBoxOk 4 ⟨1671, 1687, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_276 :
    m7bblo_10aa_evBoxOk 4 ⟨1687, 1703, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_277 :
    m7bblo_10aa_evBoxOk 4 ⟨1703, 1719, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_278 :
    m7bblo_10aa_evBoxOk 4 ⟨1719, 1735, 128, 18, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_279 :
    m7bblo_10aa_evBoxOk 4 ⟨1735, 1751, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_280 :
    m7bblo_10aa_evBoxOk 4 ⟨1751, 1767, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_281 :
    m7bblo_10aa_evBoxOk 4 ⟨1767, 1783, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_282 :
    m7bblo_10aa_evBoxOk 4 ⟨1783, 1799, 128, 18, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_283 :
    m7bblo_10aa_evBoxOk 4 ⟨1799, 1815, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_284 :
    m7bblo_10aa_evBoxOk 4 ⟨1815, 1847, 128, 17, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_285 :
    m7bblo_10aa_evBoxOk 4 ⟨1847, 1879, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_286 :
    m7bblo_10aa_evBoxOk 4 ⟨1879, 1911, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_287 :
    m7bblo_10aa_evBoxOk 4 ⟨1911, 1943, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_288 :
    m7bblo_10aa_evBoxOk 4 ⟨1943, 1975, 128, 17, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_289 :
    m7bblo_10aa_evBoxOk 4 ⟨1975, 2007, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_290 :
    m7bblo_10aa_evBoxOk 4 ⟨2007, 2039, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_291 :
    m7bblo_10aa_evBoxOk 4 ⟨2039, 2071, 128, 17, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_292 :
    m7bblo_10aa_evBoxOk 4 ⟨2071, 2103, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_293 :
    m7bblo_10aa_evBoxOk 4 ⟨2103, 2135, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_294 :
    m7bblo_10aa_evBoxOk 4 ⟨2135, 2167, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_295 :
    m7bblo_10aa_evBoxOk 4 ⟨2167, 2199, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_296 :
    m7bblo_10aa_evBoxOk 4 ⟨2199, 2231, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_297 :
    m7bblo_10aa_evBoxOk 4 ⟨2231, 2263, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_298 :
    m7bblo_10aa_evBoxOk 4 ⟨2263, 2295, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_299 :
    m7bblo_10aa_evBoxOk 4 ⟨2295, 2327, 128, 16, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_300 :
    m7bblo_10aa_evBoxOk 4 ⟨2327, 2359, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_301 :
    m7bblo_10aa_evBoxOk 4 ⟨2359, 2423, 128, 15, 5, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_302 :
    m7bblo_10aa_evBoxOk 4 ⟨2423, 2487, 128, 15, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_303 :
    m7bblo_10aa_evBoxOk 4 ⟨2487, 2551, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_304 :
    m7bblo_10aa_evBoxOk 4 ⟨2551, 2615, 128, 15, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_305 :
    m7bblo_10aa_evBoxOk 4 ⟨2615, 2679, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_306 :
    m7bblo_10aa_evBoxOk 4 ⟨2679, 2743, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_307 :
    m7bblo_10aa_evBoxOk 4 ⟨2743, 2807, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_308 :
    m7bblo_10aa_evBoxOk 4 ⟨2807, 2871, 128, 14, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_309 :
    m7bblo_10aa_evBoxOk 4 ⟨2871, 2935, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_310 :
    m7bblo_10aa_evBoxOk 4 ⟨2935, 2999, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_311 :
    m7bblo_10aa_evBoxOk 4 ⟨2999, 3063, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_312 :
    m7bblo_10aa_evBoxOk 4 ⟨3063, 3127, 128, 13, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_313 :
    m7bblo_10aa_evBoxOk 4 ⟨3127, 3191, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_314 :
    m7bblo_10aa_evBoxOk 4 ⟨3191, 3255, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_315 :
    m7bblo_10aa_evBoxOk 4 ⟨3255, 3319, 128, 12, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_316 :
    m7bblo_10aa_evBoxOk 4 ⟨3319, 3383, 128, 12, 4, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_317 :
    m7bblo_10aa_evBoxOk 4 ⟨3383, 3447, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_318 :
    m7bblo_10aa_evBoxOk 4 ⟨3447, 3511, 128, 11, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_319 :
    m7bblo_10aa_evBoxOk 4 ⟨3511, 3639, 128, 11, 4, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_320 :
    m7bblo_10aa_evBoxOk 4 ⟨3639, 3767, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_321 :
    m7bblo_10aa_evBoxOk 4 ⟨3767, 3895, 128, 10, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_322 :
    m7bblo_10aa_evBoxOk 4 ⟨3895, 4023, 128, 9, 3, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_323 :
    m7bblo_10aa_evBoxOk 4 ⟨4023, 4151, 128, 9, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_324 :
    m7bblo_10aa_evBoxOk 4 ⟨4151, 4279, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_325 :
    m7bblo_10aa_evBoxOk 4 ⟨4279, 4407, 128, 8, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_326 :
    m7bblo_10aa_evBoxOk 4 ⟨4407, 4535, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_327 :
    m7bblo_10aa_evBoxOk 4 ⟨4535, 4663, 128, 7, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_328 :
    m7bblo_10aa_evBoxOk 4 ⟨4663, 4791, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_329 :
    m7bblo_10aa_evBoxOk 4 ⟨4791, 4919, 128, 6, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_330 :
    m7bblo_10aa_evBoxOk 4 ⟨4919, 5047, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_331 :
    m7bblo_10aa_evBoxOk 4 ⟨5047, 5175, 128, 5, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_332 :
    m7bblo_10aa_evBoxOk 4 ⟨5175, 5303, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_333 :
    m7bblo_10aa_evBoxOk 4 ⟨5303, 5431, 128, 4, 3, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_334 :
    m7bblo_10aa_evBoxOk 4 ⟨5431, 5559, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_335 :
    m7bblo_10aa_evBoxOk 4 ⟨5559, 5687, 128, 3, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_336 :
    m7bblo_10aa_evBoxOk 4 ⟨5687, 5815, 128, 2, 2, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_337 :
    m7bblo_10aa_evBoxOk 4 ⟨5815, 6071, 128, 2, 2, 1⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_338 :
    m7bblo_10aa_evBoxOk 4 ⟨6071, 6144, 128, 1, 1, 0⟩ = true := by
  decide +kernel
private theorem m7bblo_10aa_ev4_ok_s0 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      811 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      5 1 (m7bblo_10aa_ev4_boxes_c0 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_0 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_1 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_2 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_3 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_4 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_5 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_6 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_7 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_8 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_9 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_10 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_11 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_12 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_13 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_14 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_15 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_16 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_17 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_18 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_19 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_20 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_21 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_22 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_23 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_24 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_25 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_26 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_27 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_28 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_29 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_30 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_31 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_32 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_33 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_34 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_35 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_36 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_37 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_38 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_39 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_40 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_41 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_42 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_43 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_44 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_45 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_46 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_47 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_48 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_49 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_50 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_51 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_52 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_53 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_54 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_55 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_56 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_57 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_58 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_59 <|
  hr
private theorem m7bblo_10aa_ev4_ok_s1 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      969 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      811 128 (m7bblo_10aa_ev4_boxes_c1 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_60 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_61 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_62 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_63 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_64 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_65 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_66 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_67 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_68 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_69 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_70 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_71 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_72 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_73 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_74 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_75 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_76 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_77 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_78 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_79 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_80 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_81 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_82 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_83 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_84 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_85 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_86 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_87 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_88 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_89 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_90 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_91 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_92 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_93 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_94 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_95 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_96 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_97 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_98 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_99 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_100 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_101 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_102 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_103 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_104 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_105 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_106 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_107 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_108 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_109 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_110 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_111 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_112 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_113 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_114 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_115 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_116 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_117 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_118 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_119 <|
  hr
private theorem m7bblo_10aa_ev4_ok_s2 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      1193 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      969 128 (m7bblo_10aa_ev4_boxes_c2 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_120 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_121 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_122 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_123 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_124 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_125 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_126 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_127 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_128 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_129 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_130 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_131 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_132 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_133 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_134 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_135 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_136 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_137 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_138 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_139 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_140 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_141 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_142 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_143 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_144 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_145 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_146 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_147 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_148 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_149 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_150 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_151 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_152 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_153 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_154 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_155 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_156 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_157 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_158 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_159 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_160 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_161 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_162 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_163 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_164 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_165 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_166 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_167 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_168 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_169 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_170 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_171 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_172 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_173 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_174 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_175 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_176 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_177 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_178 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_179 <|
  hr
private theorem m7bblo_10aa_ev4_ok_s3 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      1347 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      1193 128 (m7bblo_10aa_ev4_boxes_c3 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_180 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_181 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_182 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_183 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_184 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_185 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_186 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_187 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_188 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_189 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_190 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_191 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_192 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_193 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_194 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_195 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_196 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_197 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_198 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_199 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_200 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_201 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_202 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_203 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_204 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_205 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_206 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_207 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_208 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_209 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_210 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_211 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_212 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_213 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_214 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_215 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_216 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_217 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_218 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_219 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_220 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_221 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_222 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_223 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_224 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_225 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_226 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_227 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_228 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_229 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_230 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_231 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_232 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_233 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_234 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_235 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_236 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_237 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_238 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_239 <|
  hr
private theorem m7bblo_10aa_ev4_ok_s4 {rest : List EvenFastBox}
    (hr : checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      2327 128 rest = true) :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      1347 128 (m7bblo_10aa_ev4_boxes_c4 ++ rest) = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_240 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_241 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_242 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_243 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_244 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_245 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_246 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_247 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_248 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_249 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_250 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_251 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_252 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_253 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_254 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_255 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_256 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_257 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_258 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_259 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_260 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_261 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_262 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_263 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_264 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_265 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_266 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_267 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_268 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_269 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_270 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_271 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_272 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_273 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_274 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_275 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_276 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_277 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_278 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_279 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_280 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_281 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_282 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_283 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_284 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_285 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_286 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_287 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_288 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_289 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_290 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_291 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_292 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_293 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_294 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_295 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_296 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_297 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_298 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_299 <|
  hr
private theorem m7bblo_10aa_ev4_ok_last :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      2327 128 m7bblo_10aa_ev4_boxes_c5 = true :=
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_300 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_301 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_302 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_303 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_304 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_305 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_306 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_307 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_308 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_309 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_310 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_311 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_312 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_313 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_314 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_315 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_316 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_317 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_318 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_319 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_320 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_321 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_322 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_323 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_324 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_325 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_326 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_327 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_328 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_329 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_330 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_331 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_332 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_333 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_334 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_335 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_336 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_337 <|
  checkEvenSpinBoxesFast_cons (by decide) (by decide) m7bblo_10aa_ev4_338 <|
  checkEvenSpinBoxesFast_nil (by decide)
theorem m7bblo_10aa_ev4_ok :
    checkEvenSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bblo_10aa_m11 m7bblo_10aa_m12 m7bblo_10aa_m22
      m7bblo_10aa_m11Col m7bblo_10aa_m12Col m7bblo_10aa_m22Col
      m7bblo_10aa_hsI m7bblo_10aa_hσI m7bblo_10aa_heI
      4 48 1
      5 1 m7bblo_10aa_ev4_boxes = true :=
  m7bblo_10aa_ev4_ok_s0 <|
  m7bblo_10aa_ev4_ok_s1 <|
  m7bblo_10aa_ev4_ok_s2 <|
  m7bblo_10aa_ev4_ok_s3 <|
  m7bblo_10aa_ev4_ok_s4 <|
  m7bblo_10aa_ev4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
