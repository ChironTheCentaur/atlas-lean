/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP132Core

/-!
# Parent Odd Continuum Chunk 6 for `[64/125,1027/2000]x[2169/1600,543/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp132_od6_s0_0 :
    pcp132_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_1 :
    pcp132_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_2 :
    pcp132_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_3 :
    pcp132_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_4 :
    pcp132_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_5 :
    pcp132_odBoxOk 6
      ⟨117, 118, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_6 :
    pcp132_odBoxOk 6
      ⟨118, 119, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_7 :
    pcp132_odBoxOk 6
      ⟨238, 239, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_8 :
    pcp132_odBoxOk 6
      ⟨239, 240, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_9 :
    pcp132_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_10 :
    pcp132_odBoxOk 6
      ⟨241, 242, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_11 :
    pcp132_odBoxOk 6
      ⟨242, 243, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_12 :
    pcp132_odBoxOk 6
      ⟨243, 244, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_13 :
    pcp132_odBoxOk 6
      ⟨488, 489, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_14 :
    pcp132_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_15 :
    pcp132_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_16 :
    pcp132_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_17 :
    pcp132_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_18 :
    pcp132_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_19 :
    pcp132_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_20 :
    pcp132_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_21 :
    pcp132_odBoxOk 6
      ⟨496, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_22 :
    pcp132_odBoxOk 6
      ⟨497, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_23 :
    pcp132_odBoxOk 6
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_24 :
    pcp132_odBoxOk 6
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_25 :
    pcp132_odBoxOk 6
      ⟨503, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_26 :
    pcp132_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_27 :
    pcp132_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_28 :
    pcp132_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_29 :
    pcp132_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_30 :
    pcp132_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_31 :
    pcp132_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_32 :
    pcp132_odBoxOk 6
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_33 :
    pcp132_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_34 :
    pcp132_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_35 :
    pcp132_odBoxOk 6
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_36 :
    pcp132_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_37 :
    pcp132_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_38 :
    pcp132_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_39 :
    pcp132_odBoxOk 6
      ⟨547, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_40 :
    pcp132_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_41 :
    pcp132_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_42 :
    pcp132_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_43 :
    pcp132_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_44 :
    pcp132_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_45 :
    pcp132_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_46 :
    pcp132_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_47 :
    pcp132_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_48 :
    pcp132_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_49 :
    pcp132_odBoxOk 6
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_50 :
    pcp132_odBoxOk 6
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_51 :
    pcp132_odBoxOk 6
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_52 :
    pcp132_odBoxOk 6
      ⟨599, 607, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_53 :
    pcp132_odBoxOk 6
      ⟨607, 615, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_54 :
    pcp132_odBoxOk 6
      ⟨615, 623, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_55 :
    pcp132_odBoxOk 6
      ⟨623, 631, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_56 :
    pcp132_odBoxOk 6
      ⟨631, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_57 :
    pcp132_odBoxOk 6
      ⟨635, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_58 :
    pcp132_odBoxOk 6
      ⟨639, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_59 :
    pcp132_odBoxOk 6
      ⟨643, 647, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_60 :
    pcp132_odBoxOk 6
      ⟨647, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_61 :
    pcp132_odBoxOk 6
      ⟨651, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_62 :
    pcp132_odBoxOk 6
      ⟨655, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_63 :
    pcp132_odBoxOk 6
      ⟨659, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_64 :
    pcp132_odBoxOk 6
      ⟨663, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_65 :
    pcp132_odBoxOk 6
      ⟨667, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_66 :
    pcp132_odBoxOk 6
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_67 :
    pcp132_odBoxOk 6
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_68 :
    pcp132_odBoxOk 6
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_69 :
    pcp132_odBoxOk 6
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_70 :
    pcp132_odBoxOk 6
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_71 :
    pcp132_odBoxOk 6
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_72 :
    pcp132_odBoxOk 6
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_73 :
    pcp132_odBoxOk 6
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_74 :
    pcp132_odBoxOk 6
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_75 :
    pcp132_odBoxOk 6
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_76 :
    pcp132_odBoxOk 6
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_77 :
    pcp132_odBoxOk 6
      ⟨715, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_78 :
    pcp132_odBoxOk 6
      ⟨719, 723, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_79 :
    pcp132_odBoxOk 6
      ⟨723, 727, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_80 :
    pcp132_odBoxOk 6
      ⟨727, 731, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_81 :
    pcp132_odBoxOk 6
      ⟨731, 735, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_82 :
    pcp132_odBoxOk 6
      ⟨735, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_83 :
    pcp132_odBoxOk 6
      ⟨739, 743, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_84 :
    pcp132_odBoxOk 6
      ⟨743, 747, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_85 :
    pcp132_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_86 :
    pcp132_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_87 :
    pcp132_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_88 :
    pcp132_odBoxOk 6
      ⟨759, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_89 :
    pcp132_odBoxOk 6
      ⟨763, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_90 :
    pcp132_odBoxOk 6
      ⟨767, 771, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_91 :
    pcp132_odBoxOk 6
      ⟨771, 775, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_92 :
    pcp132_odBoxOk 6
      ⟨775, 779, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_93 :
    pcp132_odBoxOk 6
      ⟨779, 783, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_94 :
    pcp132_odBoxOk 6
      ⟨783, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_95 :
    pcp132_odBoxOk 6
      ⟨787, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_96 :
    pcp132_odBoxOk 6
      ⟨791, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_97 :
    pcp132_odBoxOk 6
      ⟨795, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_98 :
    pcp132_odBoxOk 6
      ⟨799, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_99 :
    pcp132_odBoxOk 6
      ⟨803, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_100 :
    pcp132_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_101 :
    pcp132_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_102 :
    pcp132_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_103 :
    pcp132_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_104 :
    pcp132_odBoxOk 6
      ⟨823, 831, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_105 :
    pcp132_odBoxOk 6
      ⟨831, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_106 :
    pcp132_odBoxOk 6
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_107 :
    pcp132_odBoxOk 6
      ⟨847, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_108 :
    pcp132_odBoxOk 6
      ⟨855, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_109 :
    pcp132_odBoxOk 6
      ⟨863, 871, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_110 :
    pcp132_odBoxOk 6
      ⟨871, 879, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_111 :
    pcp132_odBoxOk 6
      ⟨879, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_112 :
    pcp132_odBoxOk 6
      ⟨887, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_113 :
    pcp132_odBoxOk 6
      ⟨895, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_114 :
    pcp132_odBoxOk 6
      ⟨903, 911, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_115 :
    pcp132_odBoxOk 6
      ⟨911, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_116 :
    pcp132_odBoxOk 6
      ⟨919, 927, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_117 :
    pcp132_odBoxOk 6
      ⟨927, 935, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_118 :
    pcp132_odBoxOk 6
      ⟨935, 951, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_119 :
    pcp132_odBoxOk 6
      ⟨951, 967, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_120 :
    pcp132_odBoxOk 6
      ⟨967, 983, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_121 :
    pcp132_odBoxOk 6
      ⟨983, 999, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_122 :
    pcp132_odBoxOk 6
      ⟨999, 1015, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_123 :
    pcp132_odBoxOk 6
      ⟨1015, 1031, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_124 :
    pcp132_odBoxOk 6
      ⟨1031, 1047, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_125 :
    pcp132_odBoxOk 6
      ⟨1047, 1063, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_126 :
    pcp132_odBoxOk 6
      ⟨1063, 1079, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_127 :
    pcp132_odBoxOk 6
      ⟨1079, 1095, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_128 :
    pcp132_odBoxOk 6
      ⟨1095, 1111, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_129 :
    pcp132_odBoxOk 6
      ⟨1111, 1127, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_130 :
    pcp132_odBoxOk 6
      ⟨1127, 1143, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_131 :
    pcp132_odBoxOk 6
      ⟨1143, 1159, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_132 :
    pcp132_odBoxOk 6
      ⟨1159, 1175, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_133 :
    pcp132_odBoxOk 6
      ⟨1175, 1207, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_134 :
    pcp132_odBoxOk 6
      ⟨1207, 1239, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_135 :
    pcp132_odBoxOk 6
      ⟨1239, 1271, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_136 :
    pcp132_odBoxOk 6
      ⟨1271, 1303, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_137 :
    pcp132_odBoxOk 6
      ⟨1303, 1335, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_138 :
    pcp132_odBoxOk 6
      ⟨1335, 1367, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_139 :
    pcp132_odBoxOk 6
      ⟨1367, 1399, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_140 :
    pcp132_odBoxOk 6
      ⟨1399, 1431, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_141 :
    pcp132_odBoxOk 6
      ⟨1431, 1463, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_142 :
    pcp132_odBoxOk 6
      ⟨1463, 1495, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_143 :
    pcp132_odBoxOk 6
      ⟨1495, 1527, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_144 :
    pcp132_odBoxOk 6
      ⟨1527, 1559, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_145 :
    pcp132_odBoxOk 6
      ⟨1559, 1591, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_146 :
    pcp132_odBoxOk 6
      ⟨1591, 1623, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_147 :
    pcp132_odBoxOk 6
      ⟨1623, 1655, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_148 :
    pcp132_odBoxOk 6
      ⟨1655, 1687, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_149 :
    pcp132_odBoxOk 6
      ⟨1687, 1751, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_150 :
    pcp132_odBoxOk 6
      ⟨1751, 1815, 64, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_151 :
    pcp132_odBoxOk 6
      ⟨1815, 1879, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_152 :
    pcp132_odBoxOk 6
      ⟨1879, 1943, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_153 :
    pcp132_odBoxOk 6
      ⟨1943, 2007, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_154 :
    pcp132_odBoxOk 6
      ⟨2007, 2071, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_155 :
    pcp132_odBoxOk 6
      ⟨2071, 2135, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_156 :
    pcp132_odBoxOk 6
      ⟨2135, 2199, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_157 :
    pcp132_odBoxOk 6
      ⟨2199, 2263, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_158 :
    pcp132_odBoxOk 6
      ⟨2263, 2327, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_159 :
    pcp132_odBoxOk 6
      ⟨2327, 2391, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_160 :
    pcp132_odBoxOk 6
      ⟨2391, 2455, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_161 :
    pcp132_odBoxOk 6
      ⟨2455, 2519, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_162 :
    pcp132_odBoxOk 6
      ⟨2519, 2583, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_163 :
    pcp132_odBoxOk 6
      ⟨2583, 2647, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_164 :
    pcp132_odBoxOk 6
      ⟨2647, 2711, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_165 :
    pcp132_odBoxOk 6
      ⟨2711, 2775, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_166 :
    pcp132_odBoxOk 6
      ⟨2775, 2903, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_167 :
    pcp132_odBoxOk 6
      ⟨5806, 5975, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od6_s0_168 :
    pcp132_odBoxOk 6
      ⟨5975, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp132_od6_s0_boxes_c0 : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨114, 115, 16, 41, 9, 1, true⟩,
   ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 10, 1, true⟩, ⟨118, 119, 16, 41, 12, 1, true⟩,
   ⟨238, 239, 32, 41, 9, 1, true⟩, ⟨239, 240, 32, 41, 9, 1, true⟩,
   ⟨240, 241, 32, 41, 10, 1, false⟩, ⟨241, 242, 32, 41, 11, 1, false⟩,
   ⟨242, 243, 32, 41, 11, 1, false⟩, ⟨243, 244, 32, 41, 13, 1, false⟩,
   ⟨488, 489, 64, 41, 10, 1, false⟩, ⟨489, 490, 64, 41, 11, 1, false⟩,
   ⟨490, 491, 64, 41, 11, 1, false⟩, ⟨491, 492, 64, 41, 11, 1, false⟩,
   ⟨492, 493, 64, 41, 11, 1, false⟩, ⟨493, 494, 64, 41, 11, 1, false⟩,
   ⟨494, 495, 64, 41, 11, 1, false⟩, ⟨495, 496, 64, 41, 11, 1, false⟩,
   ⟨496, 497, 64, 41, 10, 1, false⟩, ⟨497, 499, 64, 41, 12, 1, false⟩,
   ⟨499, 501, 64, 41, 11, 1, false⟩, ⟨501, 503, 64, 41, 11, 1, false⟩,
   ⟨503, 505, 64, 41, 10, 1, false⟩, ⟨505, 507, 64, 41, 9, 1, false⟩,
   ⟨507, 509, 64, 41, 9, 1, false⟩, ⟨509, 511, 64, 41, 9, 1, false⟩,
   ⟨511, 513, 64, 41, 9, 1, false⟩, ⟨513, 515, 64, 40, 9, 1, false⟩,
   ⟨515, 519, 64, 40, 11, 1, false⟩, ⟨519, 523, 64, 40, 9, 1, false⟩,
   ⟨523, 527, 64, 40, 9, 1, false⟩, ⟨527, 531, 64, 40, 9, 1, false⟩,
   ⟨531, 535, 64, 40, 8, 1, false⟩, ⟨535, 539, 64, 40, 8, 1, false⟩,
   ⟨539, 543, 64, 40, 8, 1, false⟩, ⟨543, 547, 64, 40, 8, 1, false⟩,
   ⟨547, 551, 64, 40, 7, 1, false⟩, ⟨551, 555, 64, 40, 7, 1, false⟩,
   ⟨555, 559, 64, 40, 7, 1, false⟩, ⟨559, 563, 64, 40, 7, 1, false⟩,
   ⟨563, 567, 64, 40, 7, 1, false⟩, ⟨567, 571, 64, 40, 7, 1, false⟩,
   ⟨571, 575, 64, 40, 7, 1, false⟩, ⟨575, 579, 64, 40, 7, 1, false⟩,
   ⟨579, 583, 64, 39, 7, 1, false⟩, ⟨583, 587, 64, 39, 7, 1, false⟩,
   ⟨587, 591, 64, 39, 7, 1, false⟩, ⟨591, 595, 64, 39, 7, 1, false⟩,
   ⟨595, 599, 64, 39, 7, 1, false⟩, ⟨599, 607, 64, 39, 11, 1, false⟩,
   ⟨607, 615, 64, 39, 10, 1, false⟩, ⟨615, 623, 64, 39, 10, 1, false⟩,
   ⟨623, 631, 64, 39, 11, 1, false⟩, ⟨631, 635, 64, 39, 7, 1, false⟩,
   ⟨635, 639, 64, 39, 7, 1, false⟩, ⟨639, 643, 64, 39, 7, 1, false⟩,
   ⟨643, 647, 64, 38, 7, 1, false⟩]
def pcp132_od6_s0_boxes_c1 : List OddFastBox :=
  [⟨647, 651, 64, 38, 7, 1, false⟩, ⟨651, 655, 64, 38, 7, 1, false⟩,
   ⟨655, 659, 64, 38, 7, 1, false⟩, ⟨659, 663, 64, 38, 7, 1, false⟩,
   ⟨663, 667, 64, 38, 7, 1, false⟩, ⟨667, 671, 64, 38, 7, 1, false⟩,
   ⟨671, 675, 64, 38, 7, 1, false⟩, ⟨675, 679, 64, 38, 7, 1, false⟩,
   ⟨679, 683, 64, 38, 7, 1, false⟩, ⟨683, 687, 64, 38, 7, 1, false⟩,
   ⟨687, 691, 64, 38, 7, 1, false⟩, ⟨691, 695, 64, 38, 7, 1, false⟩,
   ⟨695, 699, 64, 38, 7, 1, false⟩, ⟨699, 703, 64, 38, 7, 1, false⟩,
   ⟨703, 707, 64, 38, 7, 1, false⟩, ⟨707, 711, 64, 37, 7, 1, false⟩,
   ⟨711, 715, 64, 37, 7, 1, false⟩, ⟨715, 719, 64, 37, 8, 1, false⟩,
   ⟨719, 723, 64, 37, 8, 1, false⟩, ⟨723, 727, 64, 37, 8, 1, false⟩,
   ⟨727, 731, 64, 37, 9, 1, false⟩, ⟨731, 735, 64, 37, 9, 1, false⟩,
   ⟨735, 739, 64, 37, 9, 1, false⟩, ⟨739, 743, 64, 37, 9, 1, false⟩,
   ⟨743, 747, 64, 37, 9, 1, false⟩, ⟨747, 751, 64, 37, 9, 1, false⟩,
   ⟨751, 755, 64, 37, 9, 1, false⟩, ⟨755, 759, 64, 37, 9, 1, false⟩,
   ⟨759, 763, 64, 37, 9, 1, false⟩, ⟨763, 767, 64, 37, 9, 1, false⟩,
   ⟨767, 771, 64, 37, 9, 1, false⟩, ⟨771, 775, 64, 36, 9, 1, false⟩,
   ⟨775, 779, 64, 36, 8, 1, false⟩, ⟨779, 783, 64, 36, 8, 1, false⟩,
   ⟨783, 787, 64, 36, 7, 1, false⟩, ⟨787, 791, 64, 36, 7, 1, false⟩,
   ⟨791, 795, 64, 36, 7, 1, false⟩, ⟨795, 799, 64, 36, 7, 1, false⟩,
   ⟨799, 803, 64, 36, 7, 1, false⟩, ⟨803, 807, 64, 36, 7, 1, false⟩,
   ⟨807, 811, 64, 36, 7, 1, false⟩, ⟨811, 815, 64, 36, 7, 1, false⟩,
   ⟨815, 819, 64, 36, 7, 1, false⟩, ⟨819, 823, 64, 36, 7, 1, false⟩,
   ⟨823, 831, 64, 36, 9, 1, false⟩, ⟨831, 839, 64, 36, 7, 1, false⟩,
   ⟨839, 847, 64, 35, 7, 1, false⟩, ⟨847, 855, 64, 35, 7, 1, false⟩,
   ⟨855, 863, 64, 35, 7, 1, false⟩, ⟨863, 871, 64, 35, 7, 1, false⟩,
   ⟨871, 879, 64, 35, 6, 1, false⟩, ⟨879, 887, 64, 35, 6, 1, false⟩,
   ⟨887, 895, 64, 35, 6, 1, false⟩, ⟨895, 903, 64, 35, 5, 1, false⟩,
   ⟨903, 911, 64, 34, 5, 1, false⟩, ⟨911, 919, 64, 34, 5, 1, false⟩,
   ⟨919, 927, 64, 34, 5, 1, false⟩, ⟨927, 935, 64, 34, 5, 1, false⟩,
   ⟨935, 951, 64, 34, 7, 1, false⟩, ⟨951, 967, 64, 34, 7, 1, false⟩]
def pcp132_od6_s0_boxes_c2 : List OddFastBox :=
  [⟨967, 983, 64, 33, 6, 1, false⟩, ⟨983, 999, 64, 33, 6, 1, false⟩,
   ⟨999, 1015, 64, 33, 5, 1, false⟩, ⟨1015, 1031, 64, 33, 5, 1, false⟩,
   ⟨1031, 1047, 64, 32, 5, 1, false⟩, ⟨1047, 1063, 64, 32, 5, 1, false⟩,
   ⟨1063, 1079, 64, 32, 5, 1, false⟩, ⟨1079, 1095, 64, 32, 5, 1, false⟩,
   ⟨1095, 1111, 64, 31, 5, 1, false⟩, ⟨1111, 1127, 64, 31, 5, 1, false⟩,
   ⟨1127, 1143, 64, 31, 5, 1, false⟩, ⟨1143, 1159, 64, 31, 5, 1, false⟩,
   ⟨1159, 1175, 64, 30, 5, 1, false⟩, ⟨1175, 1207, 64, 30, 7, 1, false⟩,
   ⟨1207, 1239, 64, 30, 6, 1, false⟩, ⟨1239, 1271, 64, 29, 5, 1, false⟩,
   ⟨1271, 1303, 64, 29, 5, 1, false⟩, ⟨1303, 1335, 64, 28, 5, 1, false⟩,
   ⟨1335, 1367, 64, 28, 5, 1, false⟩, ⟨1367, 1399, 64, 27, 5, 1, false⟩,
   ⟨1399, 1431, 64, 27, 6, 0, false⟩, ⟨1431, 1463, 64, 26, 5, 0, false⟩,
   ⟨1463, 1495, 64, 26, 5, 0, false⟩, ⟨1495, 1527, 64, 25, 5, 0, false⟩,
   ⟨1527, 1559, 64, 25, 5, 0, false⟩, ⟨1559, 1591, 64, 24, 5, 0, false⟩,
   ⟨1591, 1623, 64, 24, 5, 0, false⟩, ⟨1623, 1655, 64, 23, 5, 0, false⟩,
   ⟨1655, 1687, 64, 23, 4, 0, false⟩, ⟨1687, 1751, 64, 22, 7, 1, false⟩,
   ⟨1751, 1815, 64, 21, 6, 1, false⟩, ⟨1815, 1879, 64, 20, 6, 0, false⟩,
   ⟨1879, 1943, 64, 19, 5, 0, false⟩, ⟨1943, 2007, 64, 18, 5, 0, false⟩,
   ⟨2007, 2071, 64, 17, 5, 0, false⟩, ⟨2071, 2135, 64, 16, 5, 0, false⟩,
   ⟨2135, 2199, 64, 15, 5, 0, false⟩, ⟨2199, 2263, 64, 14, 5, 0, false⟩,
   ⟨2263, 2327, 64, 13, 5, 0, false⟩, ⟨2327, 2391, 64, 12, 4, 0, false⟩,
   ⟨2391, 2455, 64, 11, 4, 0, false⟩, ⟨2455, 2519, 64, 10, 4, 0, false⟩,
   ⟨2519, 2583, 64, 9, 4, 0, false⟩, ⟨2583, 2647, 64, 8, 4, 0, false⟩,
   ⟨2647, 2711, 64, 7, 4, 0, false⟩, ⟨2711, 2775, 64, 6, 4, 0, false⟩,
   ⟨2775, 2903, 64, 5, 5, 0, false⟩, ⟨5806, 5975, 128, 3, 3, 0, false⟩,
   ⟨5975, 6144, 128, 2, 2, 0, false⟩]
def pcp132_od6_s0_boxes : List OddFastBox :=
  pcp132_od6_s0_boxes_c0 ++ pcp132_od6_s0_boxes_c1 ++ pcp132_od6_s0_boxes_c2
private theorem pcp132_od6_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 6 48 1 6144 128
      647 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 6 48 1 6144 128
      112 16 (pcp132_od6_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_59 <|
  hr
private theorem pcp132_od6_s0_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 6 48 1 6144 128
      967 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 6 48 1 6144 128
      647 64 (pcp132_od6_s0_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_119 <|
  hr
private theorem pcp132_od6_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 6 48 1 6144 128
      967 64 pcp132_od6_s0_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od6_s0_168 <|
  checkOddSegFast_nil (by decide)
theorem pcp132_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 6 48 1 6144 128
      112 16 pcp132_od6_s0_boxes = true :=
  pcp132_od6_s0_ok_s0 <|
  pcp132_od6_s0_ok_s1 <|
  pcp132_od6_s0_ok_last

theorem pcp132_od6_s0 :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp132_alpha 48 1 6
        112 16 6144 128) :=
  pcp132_oddSeg 6 112 16 (by decide) 6144 128 (by decide)
    pcp132_od6_s0_boxes rfl pcp132_od6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
