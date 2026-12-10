/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbStripL00bCore

/-!
# Mixed Odd Chunk 6 for `[0.512,0.5135]x[1.355625,1.3575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbsl_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbsl_00b_od6_0 :
    m7bbsl_00b_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_1 :
    m7bbsl_00b_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_2 :
    m7bbsl_00b_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_3 :
    m7bbsl_00b_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_4 :
    m7bbsl_00b_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_5 :
    m7bbsl_00b_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_6 :
    m7bbsl_00b_odBoxOk 6
      ⟨118, 119, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_7 :
    m7bbsl_00b_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_8 :
    m7bbsl_00b_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_9 :
    m7bbsl_00b_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_10 :
    m7bbsl_00b_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_11 :
    m7bbsl_00b_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_12 :
    m7bbsl_00b_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_13 :
    m7bbsl_00b_odBoxOk 6
      ⟨488, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_14 :
    m7bbsl_00b_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_15 :
    m7bbsl_00b_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_16 :
    m7bbsl_00b_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_17 :
    m7bbsl_00b_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_18 :
    m7bbsl_00b_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_19 :
    m7bbsl_00b_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_20 :
    m7bbsl_00b_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_21 :
    m7bbsl_00b_odBoxOk 6
      ⟨496, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_22 :
    m7bbsl_00b_odBoxOk 6
      ⟨497, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_23 :
    m7bbsl_00b_odBoxOk 6
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_24 :
    m7bbsl_00b_odBoxOk 6
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_25 :
    m7bbsl_00b_odBoxOk 6
      ⟨503, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_26 :
    m7bbsl_00b_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_27 :
    m7bbsl_00b_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_28 :
    m7bbsl_00b_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_29 :
    m7bbsl_00b_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_30 :
    m7bbsl_00b_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_31 :
    m7bbsl_00b_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_32 :
    m7bbsl_00b_odBoxOk 6
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_33 :
    m7bbsl_00b_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_34 :
    m7bbsl_00b_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_35 :
    m7bbsl_00b_odBoxOk 6
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_36 :
    m7bbsl_00b_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_37 :
    m7bbsl_00b_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_38 :
    m7bbsl_00b_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_39 :
    m7bbsl_00b_odBoxOk 6
      ⟨547, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_40 :
    m7bbsl_00b_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_41 :
    m7bbsl_00b_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_42 :
    m7bbsl_00b_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_43 :
    m7bbsl_00b_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_44 :
    m7bbsl_00b_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_45 :
    m7bbsl_00b_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_46 :
    m7bbsl_00b_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_47 :
    m7bbsl_00b_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_48 :
    m7bbsl_00b_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_49 :
    m7bbsl_00b_odBoxOk 6
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_50 :
    m7bbsl_00b_odBoxOk 6
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_51 :
    m7bbsl_00b_odBoxOk 6
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_52 :
    m7bbsl_00b_odBoxOk 6
      ⟨599, 607, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_53 :
    m7bbsl_00b_odBoxOk 6
      ⟨607, 615, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_54 :
    m7bbsl_00b_odBoxOk 6
      ⟨615, 623, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_55 :
    m7bbsl_00b_odBoxOk 6
      ⟨623, 631, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_56 :
    m7bbsl_00b_odBoxOk 6
      ⟨631, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_57 :
    m7bbsl_00b_odBoxOk 6
      ⟨635, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_58 :
    m7bbsl_00b_odBoxOk 6
      ⟨639, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_59 :
    m7bbsl_00b_odBoxOk 6
      ⟨643, 647, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_60 :
    m7bbsl_00b_odBoxOk 6
      ⟨647, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_61 :
    m7bbsl_00b_odBoxOk 6
      ⟨651, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_62 :
    m7bbsl_00b_odBoxOk 6
      ⟨655, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_63 :
    m7bbsl_00b_odBoxOk 6
      ⟨659, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_64 :
    m7bbsl_00b_odBoxOk 6
      ⟨663, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_65 :
    m7bbsl_00b_odBoxOk 6
      ⟨667, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_66 :
    m7bbsl_00b_odBoxOk 6
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_67 :
    m7bbsl_00b_odBoxOk 6
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_68 :
    m7bbsl_00b_odBoxOk 6
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_69 :
    m7bbsl_00b_odBoxOk 6
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_70 :
    m7bbsl_00b_odBoxOk 6
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_71 :
    m7bbsl_00b_odBoxOk 6
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_72 :
    m7bbsl_00b_odBoxOk 6
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_73 :
    m7bbsl_00b_odBoxOk 6
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_74 :
    m7bbsl_00b_odBoxOk 6
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_75 :
    m7bbsl_00b_odBoxOk 6
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_76 :
    m7bbsl_00b_odBoxOk 6
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_77 :
    m7bbsl_00b_odBoxOk 6
      ⟨715, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_78 :
    m7bbsl_00b_odBoxOk 6
      ⟨719, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_79 :
    m7bbsl_00b_odBoxOk 6
      ⟨723, 727, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_80 :
    m7bbsl_00b_odBoxOk 6
      ⟨727, 731, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_81 :
    m7bbsl_00b_odBoxOk 6
      ⟨731, 735, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_82 :
    m7bbsl_00b_odBoxOk 6
      ⟨735, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_83 :
    m7bbsl_00b_odBoxOk 6
      ⟨739, 743, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_84 :
    m7bbsl_00b_odBoxOk 6
      ⟨743, 747, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_85 :
    m7bbsl_00b_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_86 :
    m7bbsl_00b_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_87 :
    m7bbsl_00b_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_88 :
    m7bbsl_00b_odBoxOk 6
      ⟨759, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_89 :
    m7bbsl_00b_odBoxOk 6
      ⟨763, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_90 :
    m7bbsl_00b_odBoxOk 6
      ⟨767, 771, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_91 :
    m7bbsl_00b_odBoxOk 6
      ⟨771, 775, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_92 :
    m7bbsl_00b_odBoxOk 6
      ⟨775, 779, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_93 :
    m7bbsl_00b_odBoxOk 6
      ⟨779, 783, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_94 :
    m7bbsl_00b_odBoxOk 6
      ⟨783, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_95 :
    m7bbsl_00b_odBoxOk 6
      ⟨787, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_96 :
    m7bbsl_00b_odBoxOk 6
      ⟨791, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_97 :
    m7bbsl_00b_odBoxOk 6
      ⟨795, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_98 :
    m7bbsl_00b_odBoxOk 6
      ⟨799, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_99 :
    m7bbsl_00b_odBoxOk 6
      ⟨803, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_100 :
    m7bbsl_00b_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_101 :
    m7bbsl_00b_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_102 :
    m7bbsl_00b_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_103 :
    m7bbsl_00b_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_104 :
    m7bbsl_00b_odBoxOk 6
      ⟨823, 831, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_105 :
    m7bbsl_00b_odBoxOk 6
      ⟨831, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_106 :
    m7bbsl_00b_odBoxOk 6
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_107 :
    m7bbsl_00b_odBoxOk 6
      ⟨847, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_108 :
    m7bbsl_00b_odBoxOk 6
      ⟨855, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_109 :
    m7bbsl_00b_odBoxOk 6
      ⟨863, 871, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_110 :
    m7bbsl_00b_odBoxOk 6
      ⟨871, 879, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_111 :
    m7bbsl_00b_odBoxOk 6
      ⟨879, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_112 :
    m7bbsl_00b_odBoxOk 6
      ⟨887, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_113 :
    m7bbsl_00b_odBoxOk 6
      ⟨895, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_114 :
    m7bbsl_00b_odBoxOk 6
      ⟨903, 911, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_115 :
    m7bbsl_00b_odBoxOk 6
      ⟨911, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_116 :
    m7bbsl_00b_odBoxOk 6
      ⟨919, 927, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_117 :
    m7bbsl_00b_odBoxOk 6
      ⟨927, 935, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_118 :
    m7bbsl_00b_odBoxOk 6
      ⟨935, 951, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_119 :
    m7bbsl_00b_odBoxOk 6
      ⟨951, 967, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_120 :
    m7bbsl_00b_odBoxOk 6
      ⟨967, 983, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_121 :
    m7bbsl_00b_odBoxOk 6
      ⟨983, 999, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_122 :
    m7bbsl_00b_odBoxOk 6
      ⟨999, 1015, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_123 :
    m7bbsl_00b_odBoxOk 6
      ⟨1015, 1031, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_124 :
    m7bbsl_00b_odBoxOk 6
      ⟨1031, 1047, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_125 :
    m7bbsl_00b_odBoxOk 6
      ⟨1047, 1063, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_126 :
    m7bbsl_00b_odBoxOk 6
      ⟨1063, 1079, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_127 :
    m7bbsl_00b_odBoxOk 6
      ⟨1079, 1095, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_128 :
    m7bbsl_00b_odBoxOk 6
      ⟨1095, 1111, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_129 :
    m7bbsl_00b_odBoxOk 6
      ⟨1111, 1127, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_130 :
    m7bbsl_00b_odBoxOk 6
      ⟨1127, 1143, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_131 :
    m7bbsl_00b_odBoxOk 6
      ⟨1143, 1159, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_132 :
    m7bbsl_00b_odBoxOk 6
      ⟨1159, 1175, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_133 :
    m7bbsl_00b_odBoxOk 6
      ⟨1175, 1207, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_134 :
    m7bbsl_00b_odBoxOk 6
      ⟨1207, 1239, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_135 :
    m7bbsl_00b_odBoxOk 6
      ⟨1239, 1271, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_136 :
    m7bbsl_00b_odBoxOk 6
      ⟨1271, 1303, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_137 :
    m7bbsl_00b_odBoxOk 6
      ⟨1303, 1335, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_138 :
    m7bbsl_00b_odBoxOk 6
      ⟨1335, 1367, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_139 :
    m7bbsl_00b_odBoxOk 6
      ⟨1367, 1399, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_140 :
    m7bbsl_00b_odBoxOk 6
      ⟨1399, 1431, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_141 :
    m7bbsl_00b_odBoxOk 6
      ⟨1431, 1463, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_142 :
    m7bbsl_00b_odBoxOk 6
      ⟨1463, 1495, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_143 :
    m7bbsl_00b_odBoxOk 6
      ⟨1495, 1527, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_144 :
    m7bbsl_00b_odBoxOk 6
      ⟨1527, 1559, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_145 :
    m7bbsl_00b_odBoxOk 6
      ⟨1559, 1591, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_146 :
    m7bbsl_00b_odBoxOk 6
      ⟨1591, 1623, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_147 :
    m7bbsl_00b_odBoxOk 6
      ⟨1623, 1655, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_148 :
    m7bbsl_00b_odBoxOk 6
      ⟨1655, 1687, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_149 :
    m7bbsl_00b_odBoxOk 6
      ⟨1687, 1751, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_150 :
    m7bbsl_00b_odBoxOk 6
      ⟨1751, 1815, 64, 21, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_151 :
    m7bbsl_00b_odBoxOk 6
      ⟨1815, 1879, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_152 :
    m7bbsl_00b_odBoxOk 6
      ⟨1879, 1943, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_153 :
    m7bbsl_00b_odBoxOk 6
      ⟨1943, 2007, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_154 :
    m7bbsl_00b_odBoxOk 6
      ⟨2007, 2071, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_155 :
    m7bbsl_00b_odBoxOk 6
      ⟨2071, 2135, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_156 :
    m7bbsl_00b_odBoxOk 6
      ⟨2135, 2199, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_157 :
    m7bbsl_00b_odBoxOk 6
      ⟨2199, 2263, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_158 :
    m7bbsl_00b_odBoxOk 6
      ⟨2263, 2327, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_159 :
    m7bbsl_00b_odBoxOk 6
      ⟨2327, 2391, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_160 :
    m7bbsl_00b_odBoxOk 6
      ⟨2391, 2455, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_161 :
    m7bbsl_00b_odBoxOk 6
      ⟨2455, 2519, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_162 :
    m7bbsl_00b_odBoxOk 6
      ⟨2519, 2583, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_163 :
    m7bbsl_00b_odBoxOk 6
      ⟨2583, 2647, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_164 :
    m7bbsl_00b_odBoxOk 6
      ⟨2647, 2711, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_165 :
    m7bbsl_00b_odBoxOk 6
      ⟨2711, 2775, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_166 :
    m7bbsl_00b_odBoxOk 6
      ⟨2775, 2903, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_167 :
    m7bbsl_00b_odBoxOk 6
      ⟨5806, 5975, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_168 :
    m7bbsl_00b_odBoxOk 6
      ⟨5975, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbsl_00b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 6
      48 1
      647 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 6
      48 1
      7 1 (m7bbsl_00b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_59 <|
  hr
private theorem m7bbsl_00b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 6
      48 1
      967 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 6
      48 1
      647 64 (m7bbsl_00b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_119 <|
  hr
private theorem m7bbsl_00b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 6
      48 1
      967 64 m7bbsl_00b_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbsl_00b_od6_168 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbsl_00b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbsl_00b_pPos m7bbsl_00b_pNeg m7bbsl_00b_pPosCol m7bbsl_00b_pNegCol
      4096 4108 10845 10860 8000 6
      48 1
      7 1 m7bbsl_00b_od6_boxes = true :=
  m7bbsl_00b_od6_ok_s0 <|
  m7bbsl_00b_od6_ok_s1 <|
  m7bbsl_00b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
