/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABA02aCore

/-!
# Mixed Odd Chunk 6 for `[0.515,0.5155]x[1.375625,1.377188]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aba_02a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aba_02a_od6_0 :
    m9aba_02a_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_1 :
    m9aba_02a_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_2 :
    m9aba_02a_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_3 :
    m9aba_02a_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_4 :
    m9aba_02a_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_5 :
    m9aba_02a_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_6 :
    m9aba_02a_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_7 :
    m9aba_02a_odBoxOk 6
      ⟨119, 120, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_8 :
    m9aba_02a_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_9 :
    m9aba_02a_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_10 :
    m9aba_02a_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_11 :
    m9aba_02a_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_12 :
    m9aba_02a_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_13 :
    m9aba_02a_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_14 :
    m9aba_02a_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_15 :
    m9aba_02a_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_16 :
    m9aba_02a_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_17 :
    m9aba_02a_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_18 :
    m9aba_02a_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_19 :
    m9aba_02a_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_20 :
    m9aba_02a_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_21 :
    m9aba_02a_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_22 :
    m9aba_02a_odBoxOk 6
      ⟨499, 500, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_23 :
    m9aba_02a_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_24 :
    m9aba_02a_odBoxOk 6
      ⟨501, 503, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_25 :
    m9aba_02a_odBoxOk 6
      ⟨503, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_26 :
    m9aba_02a_odBoxOk 6
      ⟨505, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_27 :
    m9aba_02a_odBoxOk 6
      ⟨507, 509, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_28 :
    m9aba_02a_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_29 :
    m9aba_02a_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_30 :
    m9aba_02a_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_31 :
    m9aba_02a_odBoxOk 6
      ⟨515, 519, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_32 :
    m9aba_02a_odBoxOk 6
      ⟨519, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_33 :
    m9aba_02a_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_34 :
    m9aba_02a_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_35 :
    m9aba_02a_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_36 :
    m9aba_02a_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_37 :
    m9aba_02a_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_38 :
    m9aba_02a_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_39 :
    m9aba_02a_odBoxOk 6
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_40 :
    m9aba_02a_odBoxOk 6
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_41 :
    m9aba_02a_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_42 :
    m9aba_02a_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_43 :
    m9aba_02a_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_44 :
    m9aba_02a_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_45 :
    m9aba_02a_odBoxOk 6
      ⟨571, 579, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_46 :
    m9aba_02a_odBoxOk 6
      ⟨579, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_47 :
    m9aba_02a_odBoxOk 6
      ⟨587, 595, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_48 :
    m9aba_02a_odBoxOk 6
      ⟨595, 603, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_49 :
    m9aba_02a_odBoxOk 6
      ⟨603, 611, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_50 :
    m9aba_02a_odBoxOk 6
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_51 :
    m9aba_02a_odBoxOk 6
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_52 :
    m9aba_02a_odBoxOk 6
      ⟨627, 635, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_53 :
    m9aba_02a_odBoxOk 6
      ⟨635, 643, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_54 :
    m9aba_02a_odBoxOk 6
      ⟨643, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_55 :
    m9aba_02a_odBoxOk 6
      ⟨651, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_56 :
    m9aba_02a_odBoxOk 6
      ⟨659, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_57 :
    m9aba_02a_odBoxOk 6
      ⟨667, 675, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_58 :
    m9aba_02a_odBoxOk 6
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_59 :
    m9aba_02a_odBoxOk 6
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_60 :
    m9aba_02a_odBoxOk 6
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_61 :
    m9aba_02a_odBoxOk 6
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_62 :
    m9aba_02a_odBoxOk 6
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_63 :
    m9aba_02a_odBoxOk 6
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_64 :
    m9aba_02a_odBoxOk 6
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_65 :
    m9aba_02a_odBoxOk 6
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_66 :
    m9aba_02a_odBoxOk 6
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_67 :
    m9aba_02a_odBoxOk 6
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_68 :
    m9aba_02a_odBoxOk 6
      ⟨715, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_69 :
    m9aba_02a_odBoxOk 6
      ⟨719, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_70 :
    m9aba_02a_odBoxOk 6
      ⟨723, 727, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_71 :
    m9aba_02a_odBoxOk 6
      ⟨727, 731, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_72 :
    m9aba_02a_odBoxOk 6
      ⟨731, 735, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_73 :
    m9aba_02a_odBoxOk 6
      ⟨735, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_74 :
    m9aba_02a_odBoxOk 6
      ⟨739, 743, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_75 :
    m9aba_02a_odBoxOk 6
      ⟨743, 747, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_76 :
    m9aba_02a_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_77 :
    m9aba_02a_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_78 :
    m9aba_02a_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_79 :
    m9aba_02a_odBoxOk 6
      ⟨759, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_80 :
    m9aba_02a_odBoxOk 6
      ⟨763, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_81 :
    m9aba_02a_odBoxOk 6
      ⟨767, 771, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_82 :
    m9aba_02a_odBoxOk 6
      ⟨771, 775, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_83 :
    m9aba_02a_odBoxOk 6
      ⟨775, 779, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_84 :
    m9aba_02a_odBoxOk 6
      ⟨779, 783, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_85 :
    m9aba_02a_odBoxOk 6
      ⟨783, 787, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_86 :
    m9aba_02a_odBoxOk 6
      ⟨787, 791, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_87 :
    m9aba_02a_odBoxOk 6
      ⟨791, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_88 :
    m9aba_02a_odBoxOk 6
      ⟨795, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_89 :
    m9aba_02a_odBoxOk 6
      ⟨799, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_90 :
    m9aba_02a_odBoxOk 6
      ⟨803, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_91 :
    m9aba_02a_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_92 :
    m9aba_02a_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_93 :
    m9aba_02a_odBoxOk 6
      ⟨815, 823, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_94 :
    m9aba_02a_odBoxOk 6
      ⟨823, 831, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_95 :
    m9aba_02a_odBoxOk 6
      ⟨831, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_96 :
    m9aba_02a_odBoxOk 6
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_97 :
    m9aba_02a_odBoxOk 6
      ⟨847, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_98 :
    m9aba_02a_odBoxOk 6
      ⟨855, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_99 :
    m9aba_02a_odBoxOk 6
      ⟨863, 871, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_100 :
    m9aba_02a_odBoxOk 6
      ⟨871, 879, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_101 :
    m9aba_02a_odBoxOk 6
      ⟨879, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_102 :
    m9aba_02a_odBoxOk 6
      ⟨887, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_103 :
    m9aba_02a_odBoxOk 6
      ⟨895, 903, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_104 :
    m9aba_02a_odBoxOk 6
      ⟨903, 911, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_105 :
    m9aba_02a_odBoxOk 6
      ⟨911, 927, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_106 :
    m9aba_02a_odBoxOk 6
      ⟨927, 943, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_107 :
    m9aba_02a_odBoxOk 6
      ⟨943, 959, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_108 :
    m9aba_02a_odBoxOk 6
      ⟨959, 975, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_109 :
    m9aba_02a_odBoxOk 6
      ⟨975, 991, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_110 :
    m9aba_02a_odBoxOk 6
      ⟨991, 1007, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_111 :
    m9aba_02a_odBoxOk 6
      ⟨1007, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_112 :
    m9aba_02a_odBoxOk 6
      ⟨1023, 1039, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_113 :
    m9aba_02a_odBoxOk 6
      ⟨1039, 1055, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_114 :
    m9aba_02a_odBoxOk 6
      ⟨1055, 1071, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_115 :
    m9aba_02a_odBoxOk 6
      ⟨1071, 1087, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_116 :
    m9aba_02a_odBoxOk 6
      ⟨1087, 1103, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_117 :
    m9aba_02a_odBoxOk 6
      ⟨1103, 1119, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_118 :
    m9aba_02a_odBoxOk 6
      ⟨1119, 1135, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_119 :
    m9aba_02a_odBoxOk 6
      ⟨1135, 1167, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_120 :
    m9aba_02a_odBoxOk 6
      ⟨1167, 1199, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_121 :
    m9aba_02a_odBoxOk 6
      ⟨1199, 1231, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_122 :
    m9aba_02a_odBoxOk 6
      ⟨1231, 1263, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_123 :
    m9aba_02a_odBoxOk 6
      ⟨1263, 1295, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_124 :
    m9aba_02a_odBoxOk 6
      ⟨1295, 1327, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_125 :
    m9aba_02a_odBoxOk 6
      ⟨1327, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_126 :
    m9aba_02a_odBoxOk 6
      ⟨1359, 1391, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_127 :
    m9aba_02a_odBoxOk 6
      ⟨1391, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_128 :
    m9aba_02a_odBoxOk 6
      ⟨1423, 1455, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_129 :
    m9aba_02a_odBoxOk 6
      ⟨1455, 1487, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_130 :
    m9aba_02a_odBoxOk 6
      ⟨1487, 1519, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_131 :
    m9aba_02a_odBoxOk 6
      ⟨1519, 1551, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_132 :
    m9aba_02a_odBoxOk 6
      ⟨1551, 1583, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_133 :
    m9aba_02a_odBoxOk 6
      ⟨1583, 1615, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_134 :
    m9aba_02a_odBoxOk 6
      ⟨1615, 1679, 64, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_135 :
    m9aba_02a_odBoxOk 6
      ⟨1679, 1743, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_136 :
    m9aba_02a_odBoxOk 6
      ⟨1743, 1807, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_137 :
    m9aba_02a_odBoxOk 6
      ⟨1807, 1871, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_138 :
    m9aba_02a_odBoxOk 6
      ⟨1871, 1935, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_139 :
    m9aba_02a_odBoxOk 6
      ⟨1935, 1999, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_140 :
    m9aba_02a_odBoxOk 6
      ⟨1999, 2063, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_141 :
    m9aba_02a_odBoxOk 6
      ⟨2063, 2127, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_142 :
    m9aba_02a_odBoxOk 6
      ⟨2127, 2191, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_143 :
    m9aba_02a_odBoxOk 6
      ⟨2191, 2255, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_144 :
    m9aba_02a_odBoxOk 6
      ⟨2255, 2319, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_145 :
    m9aba_02a_odBoxOk 6
      ⟨2319, 2383, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_146 :
    m9aba_02a_odBoxOk 6
      ⟨2383, 2447, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_147 :
    m9aba_02a_odBoxOk 6
      ⟨2447, 2511, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_148 :
    m9aba_02a_odBoxOk 6
      ⟨2511, 2575, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_149 :
    m9aba_02a_odBoxOk 6
      ⟨2575, 2639, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_150 :
    m9aba_02a_odBoxOk 6
      ⟨2639, 2767, 64, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_151 :
    m9aba_02a_odBoxOk 6
      ⟨2767, 2895, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_152 :
    m9aba_02a_odBoxOk 6
      ⟨5790, 5967, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_153 :
    m9aba_02a_odBoxOk 6
      ⟨5967, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aba_02a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 6
      48 1
      683 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 6
      48 1
      7 1 (m9aba_02a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_59 <|
  hr
private theorem m9aba_02a_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 6
      48 1
      1167 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 6
      48 1
      683 64 (m9aba_02a_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_119 <|
  hr
private theorem m9aba_02a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 6
      48 1
      1167 64 m9aba_02a_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aba_02a_od6_153 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aba_02a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aba_02a_pPos m9aba_02a_pNeg m9aba_02a_pPosCol m9aba_02a_pNegCol
      8240 8248 22010 22035 16000 6
      48 1
      7 1 m9aba_02a_od6_boxes = true :=
  m9aba_02a_od6_ok_s0 <|
  m9aba_02a_od6_ok_s1 <|
  m9aba_02a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
