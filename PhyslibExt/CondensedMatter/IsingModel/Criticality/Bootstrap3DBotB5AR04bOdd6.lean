/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR04bCore

/-!
# Mixed Odd Chunk 6 for `[0.5177,0.5184]x[1.381375,1.382083]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5ar_04b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_04b_od6_0 :
    b5ar_04b_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_1 :
    b5ar_04b_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_2 :
    b5ar_04b_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_3 :
    b5ar_04b_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_4 :
    b5ar_04b_odBoxOk 6
      ⟨116, 117, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_5 :
    b5ar_04b_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_6 :
    b5ar_04b_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_7 :
    b5ar_04b_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_8 :
    b5ar_04b_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_9 :
    b5ar_04b_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_10 :
    b5ar_04b_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_11 :
    b5ar_04b_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_12 :
    b5ar_04b_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_13 :
    b5ar_04b_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_14 :
    b5ar_04b_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_15 :
    b5ar_04b_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_16 :
    b5ar_04b_odBoxOk 6
      ⟨485, 486, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_17 :
    b5ar_04b_odBoxOk 6
      ⟨972, 973, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_18 :
    b5ar_04b_odBoxOk 6
      ⟨973, 974, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_19 :
    b5ar_04b_odBoxOk 6
      ⟨974, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_20 :
    b5ar_04b_odBoxOk 6
      ⟨975, 976, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_21 :
    b5ar_04b_odBoxOk 6
      ⟨976, 977, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_22 :
    b5ar_04b_odBoxOk 6
      ⟨977, 978, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_23 :
    b5ar_04b_odBoxOk 6
      ⟨978, 979, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_24 :
    b5ar_04b_odBoxOk 6
      ⟨979, 980, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_25 :
    b5ar_04b_odBoxOk 6
      ⟨980, 981, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_26 :
    b5ar_04b_odBoxOk 6
      ⟨981, 982, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_27 :
    b5ar_04b_odBoxOk 6
      ⟨982, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_28 :
    b5ar_04b_odBoxOk 6
      ⟨983, 984, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_29 :
    b5ar_04b_odBoxOk 6
      ⟨492, 493, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_30 :
    b5ar_04b_odBoxOk 6
      ⟨493, 494, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_31 :
    b5ar_04b_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_32 :
    b5ar_04b_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_33 :
    b5ar_04b_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_34 :
    b5ar_04b_odBoxOk 6
      ⟨497, 498, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_35 :
    b5ar_04b_odBoxOk 6
      ⟨498, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_36 :
    b5ar_04b_odBoxOk 6
      ⟨499, 501, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_37 :
    b5ar_04b_odBoxOk 6
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_38 :
    b5ar_04b_odBoxOk 6
      ⟨503, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_39 :
    b5ar_04b_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_40 :
    b5ar_04b_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_41 :
    b5ar_04b_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_42 :
    b5ar_04b_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_43 :
    b5ar_04b_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_44 :
    b5ar_04b_odBoxOk 6
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_45 :
    b5ar_04b_odBoxOk 6
      ⟨517, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_46 :
    b5ar_04b_odBoxOk 6
      ⟨519, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_47 :
    b5ar_04b_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_48 :
    b5ar_04b_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_49 :
    b5ar_04b_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_50 :
    b5ar_04b_odBoxOk 6
      ⟨535, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_51 :
    b5ar_04b_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_52 :
    b5ar_04b_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_53 :
    b5ar_04b_odBoxOk 6
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_54 :
    b5ar_04b_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_55 :
    b5ar_04b_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_56 :
    b5ar_04b_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_57 :
    b5ar_04b_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_58 :
    b5ar_04b_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_59 :
    b5ar_04b_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_60 :
    b5ar_04b_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_61 :
    b5ar_04b_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_62 :
    b5ar_04b_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_63 :
    b5ar_04b_odBoxOk 6
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_64 :
    b5ar_04b_odBoxOk 6
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_65 :
    b5ar_04b_odBoxOk 6
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_66 :
    b5ar_04b_odBoxOk 6
      ⟨599, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_67 :
    b5ar_04b_odBoxOk 6
      ⟨603, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_68 :
    b5ar_04b_odBoxOk 6
      ⟨607, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_69 :
    b5ar_04b_odBoxOk 6
      ⟨611, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_70 :
    b5ar_04b_odBoxOk 6
      ⟨615, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_71 :
    b5ar_04b_odBoxOk 6
      ⟨619, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_72 :
    b5ar_04b_odBoxOk 6
      ⟨623, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_73 :
    b5ar_04b_odBoxOk 6
      ⟨627, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_74 :
    b5ar_04b_odBoxOk 6
      ⟨631, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_75 :
    b5ar_04b_odBoxOk 6
      ⟨635, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_76 :
    b5ar_04b_odBoxOk 6
      ⟨639, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_77 :
    b5ar_04b_odBoxOk 6
      ⟨643, 647, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_78 :
    b5ar_04b_odBoxOk 6
      ⟨647, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_79 :
    b5ar_04b_odBoxOk 6
      ⟨651, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_80 :
    b5ar_04b_odBoxOk 6
      ⟨655, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_81 :
    b5ar_04b_odBoxOk 6
      ⟨659, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_82 :
    b5ar_04b_odBoxOk 6
      ⟨663, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_83 :
    b5ar_04b_odBoxOk 6
      ⟨667, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_84 :
    b5ar_04b_odBoxOk 6
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_85 :
    b5ar_04b_odBoxOk 6
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_86 :
    b5ar_04b_odBoxOk 6
      ⟨679, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_87 :
    b5ar_04b_odBoxOk 6
      ⟨683, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_88 :
    b5ar_04b_odBoxOk 6
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_89 :
    b5ar_04b_odBoxOk 6
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_90 :
    b5ar_04b_odBoxOk 6
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_91 :
    b5ar_04b_odBoxOk 6
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_92 :
    b5ar_04b_odBoxOk 6
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_93 :
    b5ar_04b_odBoxOk 6
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_94 :
    b5ar_04b_odBoxOk 6
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_95 :
    b5ar_04b_odBoxOk 6
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_96 :
    b5ar_04b_odBoxOk 6
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_97 :
    b5ar_04b_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_98 :
    b5ar_04b_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_99 :
    b5ar_04b_odBoxOk 6
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_100 :
    b5ar_04b_odBoxOk 6
      ⟨735, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_101 :
    b5ar_04b_odBoxOk 6
      ⟨739, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_102 :
    b5ar_04b_odBoxOk 6
      ⟨743, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_103 :
    b5ar_04b_odBoxOk 6
      ⟨747, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_104 :
    b5ar_04b_odBoxOk 6
      ⟨751, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_105 :
    b5ar_04b_odBoxOk 6
      ⟨755, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_106 :
    b5ar_04b_odBoxOk 6
      ⟨759, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_107 :
    b5ar_04b_odBoxOk 6
      ⟨763, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_108 :
    b5ar_04b_odBoxOk 6
      ⟨767, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_109 :
    b5ar_04b_odBoxOk 6
      ⟨771, 775, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_110 :
    b5ar_04b_odBoxOk 6
      ⟨775, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_111 :
    b5ar_04b_odBoxOk 6
      ⟨779, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_112 :
    b5ar_04b_odBoxOk 6
      ⟨783, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_113 :
    b5ar_04b_odBoxOk 6
      ⟨787, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_114 :
    b5ar_04b_odBoxOk 6
      ⟨791, 795, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_115 :
    b5ar_04b_odBoxOk 6
      ⟨795, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_116 :
    b5ar_04b_odBoxOk 6
      ⟨799, 803, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_117 :
    b5ar_04b_odBoxOk 6
      ⟨803, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_118 :
    b5ar_04b_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_119 :
    b5ar_04b_odBoxOk 6
      ⟨811, 819, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_120 :
    b5ar_04b_odBoxOk 6
      ⟨819, 827, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_121 :
    b5ar_04b_odBoxOk 6
      ⟨827, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_122 :
    b5ar_04b_odBoxOk 6
      ⟨835, 843, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_123 :
    b5ar_04b_odBoxOk 6
      ⟨843, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_124 :
    b5ar_04b_odBoxOk 6
      ⟨851, 859, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_125 :
    b5ar_04b_odBoxOk 6
      ⟨859, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_126 :
    b5ar_04b_odBoxOk 6
      ⟨867, 875, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_127 :
    b5ar_04b_odBoxOk 6
      ⟨875, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_128 :
    b5ar_04b_odBoxOk 6
      ⟨883, 891, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_129 :
    b5ar_04b_odBoxOk 6
      ⟨891, 899, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_130 :
    b5ar_04b_odBoxOk 6
      ⟨899, 907, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_131 :
    b5ar_04b_odBoxOk 6
      ⟨907, 915, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_132 :
    b5ar_04b_odBoxOk 6
      ⟨915, 923, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_133 :
    b5ar_04b_odBoxOk 6
      ⟨923, 931, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_134 :
    b5ar_04b_odBoxOk 6
      ⟨931, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_135 :
    b5ar_04b_odBoxOk 6
      ⟨939, 947, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_136 :
    b5ar_04b_odBoxOk 6
      ⟨947, 963, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_137 :
    b5ar_04b_odBoxOk 6
      ⟨963, 979, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_138 :
    b5ar_04b_odBoxOk 6
      ⟨979, 995, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_139 :
    b5ar_04b_odBoxOk 6
      ⟨995, 1011, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_140 :
    b5ar_04b_odBoxOk 6
      ⟨1011, 1027, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_141 :
    b5ar_04b_odBoxOk 6
      ⟨1027, 1043, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_142 :
    b5ar_04b_odBoxOk 6
      ⟨1043, 1059, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_143 :
    b5ar_04b_odBoxOk 6
      ⟨1059, 1075, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_144 :
    b5ar_04b_odBoxOk 6
      ⟨1075, 1091, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_145 :
    b5ar_04b_odBoxOk 6
      ⟨1091, 1107, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_146 :
    b5ar_04b_odBoxOk 6
      ⟨1107, 1123, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_147 :
    b5ar_04b_odBoxOk 6
      ⟨1123, 1139, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_148 :
    b5ar_04b_odBoxOk 6
      ⟨1139, 1155, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_149 :
    b5ar_04b_odBoxOk 6
      ⟨1155, 1171, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_150 :
    b5ar_04b_odBoxOk 6
      ⟨1171, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_151 :
    b5ar_04b_odBoxOk 6
      ⟨1187, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_152 :
    b5ar_04b_odBoxOk 6
      ⟨1203, 1235, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_153 :
    b5ar_04b_odBoxOk 6
      ⟨1235, 1267, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_154 :
    b5ar_04b_odBoxOk 6
      ⟨1267, 1299, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_155 :
    b5ar_04b_odBoxOk 6
      ⟨1299, 1331, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_156 :
    b5ar_04b_odBoxOk 6
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_157 :
    b5ar_04b_odBoxOk 6
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_158 :
    b5ar_04b_odBoxOk 6
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_159 :
    b5ar_04b_odBoxOk 6
      ⟨1427, 1459, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_160 :
    b5ar_04b_odBoxOk 6
      ⟨1459, 1491, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_161 :
    b5ar_04b_odBoxOk 6
      ⟨1491, 1523, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_162 :
    b5ar_04b_odBoxOk 6
      ⟨1523, 1555, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_163 :
    b5ar_04b_odBoxOk 6
      ⟨1555, 1587, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_164 :
    b5ar_04b_odBoxOk 6
      ⟨1587, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_165 :
    b5ar_04b_odBoxOk 6
      ⟨1619, 1651, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_166 :
    b5ar_04b_odBoxOk 6
      ⟨1651, 1683, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_167 :
    b5ar_04b_odBoxOk 6
      ⟨1683, 1715, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_168 :
    b5ar_04b_odBoxOk 6
      ⟨1715, 1779, 64, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_169 :
    b5ar_04b_odBoxOk 6
      ⟨1779, 1843, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_170 :
    b5ar_04b_odBoxOk 6
      ⟨1843, 1907, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_171 :
    b5ar_04b_odBoxOk 6
      ⟨1907, 1971, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_172 :
    b5ar_04b_odBoxOk 6
      ⟨1971, 2035, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_173 :
    b5ar_04b_odBoxOk 6
      ⟨2035, 2099, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_174 :
    b5ar_04b_odBoxOk 6
      ⟨2099, 2163, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_175 :
    b5ar_04b_odBoxOk 6
      ⟨2163, 2227, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_176 :
    b5ar_04b_odBoxOk 6
      ⟨2227, 2291, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_177 :
    b5ar_04b_odBoxOk 6
      ⟨2291, 2355, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_178 :
    b5ar_04b_odBoxOk 6
      ⟨2355, 2419, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_179 :
    b5ar_04b_odBoxOk 6
      ⟨2419, 2483, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_180 :
    b5ar_04b_odBoxOk 6
      ⟨2483, 2547, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_181 :
    b5ar_04b_odBoxOk 6
      ⟨2547, 2611, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_182 :
    b5ar_04b_odBoxOk 6
      ⟨2611, 2675, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_183 :
    b5ar_04b_odBoxOk 6
      ⟨2675, 2739, 64, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_184 :
    b5ar_04b_odBoxOk 6
      ⟨2739, 2867, 64, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_185 :
    b5ar_04b_odBoxOk 6
      ⟨5734, 5939, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_186 :
    b5ar_04b_odBoxOk 6
      ⟨5939, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_04b_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      575 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      7 1 (b5ar_04b_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_59 <|
  hr
private theorem b5ar_04b_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      819 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      575 64 (b5ar_04b_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_119 <|
  hr
private theorem b5ar_04b_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      2483 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      819 64 (b5ar_04b_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_179 <|
  hr
private theorem b5ar_04b_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      2483 64 b5ar_04b_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_04b_od6_186 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_04b_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_04b_pPos b5ar_04b_pNeg b5ar_04b_pPosCol b5ar_04b_pNegCol
      62124 62208 165765 165850 120000 6
      48 1
      7 1 b5ar_04b_od6_boxes = true :=
  b5ar_04b_od6_ok_s0 <|
  b5ar_04b_od6_ok_s1 <|
  b5ar_04b_od6_ok_s2 <|
  b5ar_04b_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
