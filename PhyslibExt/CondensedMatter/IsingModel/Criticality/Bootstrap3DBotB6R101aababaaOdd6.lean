/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R101aababaaCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.517044]x[1.397375,1.397438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r1_01aababaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_01aababaa_od6_0 :
    b6r1_01aababaa_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_1 :
    b6r1_01aababaa_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_2 :
    b6r1_01aababaa_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_3 :
    b6r1_01aababaa_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_4 :
    b6r1_01aababaa_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_5 :
    b6r1_01aababaa_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_6 :
    b6r1_01aababaa_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_7 :
    b6r1_01aababaa_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_8 :
    b6r1_01aababaa_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_9 :
    b6r1_01aababaa_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_10 :
    b6r1_01aababaa_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_11 :
    b6r1_01aababaa_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_12 :
    b6r1_01aababaa_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_13 :
    b6r1_01aababaa_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_14 :
    b6r1_01aababaa_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_15 :
    b6r1_01aababaa_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_16 :
    b6r1_01aababaa_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_17 :
    b6r1_01aababaa_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_18 :
    b6r1_01aababaa_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_19 :
    b6r1_01aababaa_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_20 :
    b6r1_01aababaa_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_21 :
    b6r1_01aababaa_odBoxOk 6
      ⟨506, 507, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_22 :
    b6r1_01aababaa_odBoxOk 6
      ⟨507, 508, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_23 :
    b6r1_01aababaa_odBoxOk 6
      ⟨508, 509, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_24 :
    b6r1_01aababaa_odBoxOk 6
      ⟨509, 510, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_25 :
    b6r1_01aababaa_odBoxOk 6
      ⟨510, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_26 :
    b6r1_01aababaa_odBoxOk 6
      ⟨511, 512, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_27 :
    b6r1_01aababaa_odBoxOk 6
      ⟨512, 513, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_28 :
    b6r1_01aababaa_odBoxOk 6
      ⟨513, 515, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_29 :
    b6r1_01aababaa_odBoxOk 6
      ⟨515, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_30 :
    b6r1_01aababaa_odBoxOk 6
      ⟨517, 519, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_31 :
    b6r1_01aababaa_odBoxOk 6
      ⟨519, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_32 :
    b6r1_01aababaa_odBoxOk 6
      ⟨521, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_33 :
    b6r1_01aababaa_odBoxOk 6
      ⟨523, 527, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_34 :
    b6r1_01aababaa_odBoxOk 6
      ⟨527, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_35 :
    b6r1_01aababaa_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_36 :
    b6r1_01aababaa_odBoxOk 6
      ⟨535, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_37 :
    b6r1_01aababaa_odBoxOk 6
      ⟨539, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_38 :
    b6r1_01aababaa_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_39 :
    b6r1_01aababaa_odBoxOk 6
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_40 :
    b6r1_01aababaa_odBoxOk 6
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_41 :
    b6r1_01aababaa_odBoxOk 6
      ⟨555, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_42 :
    b6r1_01aababaa_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_43 :
    b6r1_01aababaa_odBoxOk 6
      ⟨563, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_44 :
    b6r1_01aababaa_odBoxOk 6
      ⟨571, 579, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_45 :
    b6r1_01aababaa_odBoxOk 6
      ⟨579, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_46 :
    b6r1_01aababaa_odBoxOk 6
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_47 :
    b6r1_01aababaa_odBoxOk 6
      ⟨595, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_48 :
    b6r1_01aababaa_odBoxOk 6
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_49 :
    b6r1_01aababaa_odBoxOk 6
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_50 :
    b6r1_01aababaa_odBoxOk 6
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_51 :
    b6r1_01aababaa_odBoxOk 6
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_52 :
    b6r1_01aababaa_odBoxOk 6
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_53 :
    b6r1_01aababaa_odBoxOk 6
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_54 :
    b6r1_01aababaa_odBoxOk 6
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_55 :
    b6r1_01aababaa_odBoxOk 6
      ⟨659, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_56 :
    b6r1_01aababaa_odBoxOk 6
      ⟨667, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_57 :
    b6r1_01aababaa_odBoxOk 6
      ⟨675, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_58 :
    b6r1_01aababaa_odBoxOk 6
      ⟨683, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_59 :
    b6r1_01aababaa_odBoxOk 6
      ⟨691, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_60 :
    b6r1_01aababaa_odBoxOk 6
      ⟨699, 707, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_61 :
    b6r1_01aababaa_odBoxOk 6
      ⟨707, 715, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_62 :
    b6r1_01aababaa_odBoxOk 6
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_63 :
    b6r1_01aababaa_odBoxOk 6
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_64 :
    b6r1_01aababaa_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_65 :
    b6r1_01aababaa_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_66 :
    b6r1_01aababaa_odBoxOk 6
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_67 :
    b6r1_01aababaa_odBoxOk 6
      ⟨735, 739, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_68 :
    b6r1_01aababaa_odBoxOk 6
      ⟨739, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_69 :
    b6r1_01aababaa_odBoxOk 6
      ⟨743, 747, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_70 :
    b6r1_01aababaa_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_71 :
    b6r1_01aababaa_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_72 :
    b6r1_01aababaa_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_73 :
    b6r1_01aababaa_odBoxOk 6
      ⟨759, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_74 :
    b6r1_01aababaa_odBoxOk 6
      ⟨761, 763, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_75 :
    b6r1_01aababaa_odBoxOk 6
      ⟨763, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_76 :
    b6r1_01aababaa_odBoxOk 6
      ⟨765, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_77 :
    b6r1_01aababaa_odBoxOk 6
      ⟨767, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_78 :
    b6r1_01aababaa_odBoxOk 6
      ⟨769, 771, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_79 :
    b6r1_01aababaa_odBoxOk 6
      ⟨771, 773, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_80 :
    b6r1_01aababaa_odBoxOk 6
      ⟨773, 775, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_81 :
    b6r1_01aababaa_odBoxOk 6
      ⟨775, 777, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_82 :
    b6r1_01aababaa_odBoxOk 6
      ⟨777, 779, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_83 :
    b6r1_01aababaa_odBoxOk 6
      ⟨779, 781, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_84 :
    b6r1_01aababaa_odBoxOk 6
      ⟨781, 783, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_85 :
    b6r1_01aababaa_odBoxOk 6
      ⟨783, 785, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_86 :
    b6r1_01aababaa_odBoxOk 6
      ⟨785, 787, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_87 :
    b6r1_01aababaa_odBoxOk 6
      ⟨787, 789, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_88 :
    b6r1_01aababaa_odBoxOk 6
      ⟨789, 791, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_89 :
    b6r1_01aababaa_odBoxOk 6
      ⟨791, 793, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_90 :
    b6r1_01aababaa_odBoxOk 6
      ⟨793, 795, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_91 :
    b6r1_01aababaa_odBoxOk 6
      ⟨795, 797, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_92 :
    b6r1_01aababaa_odBoxOk 6
      ⟨797, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_93 :
    b6r1_01aababaa_odBoxOk 6
      ⟨799, 803, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_94 :
    b6r1_01aababaa_odBoxOk 6
      ⟨803, 807, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_95 :
    b6r1_01aababaa_odBoxOk 6
      ⟨807, 811, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_96 :
    b6r1_01aababaa_odBoxOk 6
      ⟨811, 815, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_97 :
    b6r1_01aababaa_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_98 :
    b6r1_01aababaa_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_99 :
    b6r1_01aababaa_odBoxOk 6
      ⟨823, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_100 :
    b6r1_01aababaa_odBoxOk 6
      ⟨827, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_101 :
    b6r1_01aababaa_odBoxOk 6
      ⟨831, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_102 :
    b6r1_01aababaa_odBoxOk 6
      ⟨835, 843, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_103 :
    b6r1_01aababaa_odBoxOk 6
      ⟨843, 851, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_104 :
    b6r1_01aababaa_odBoxOk 6
      ⟨851, 859, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_105 :
    b6r1_01aababaa_odBoxOk 6
      ⟨859, 867, 64, 35, 11, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_106 :
    b6r1_01aababaa_odBoxOk 6
      ⟨867, 875, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_107 :
    b6r1_01aababaa_odBoxOk 6
      ⟨875, 883, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_108 :
    b6r1_01aababaa_odBoxOk 6
      ⟨883, 891, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_109 :
    b6r1_01aababaa_odBoxOk 6
      ⟨891, 899, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_110 :
    b6r1_01aababaa_odBoxOk 6
      ⟨899, 907, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_111 :
    b6r1_01aababaa_odBoxOk 6
      ⟨907, 915, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_112 :
    b6r1_01aababaa_odBoxOk 6
      ⟨915, 931, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_113 :
    b6r1_01aababaa_odBoxOk 6
      ⟨931, 947, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_114 :
    b6r1_01aababaa_odBoxOk 6
      ⟨947, 963, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_115 :
    b6r1_01aababaa_odBoxOk 6
      ⟨963, 979, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_116 :
    b6r1_01aababaa_odBoxOk 6
      ⟨979, 995, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_117 :
    b6r1_01aababaa_odBoxOk 6
      ⟨995, 1011, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_118 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1011, 1027, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_119 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1027, 1043, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_120 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1043, 1059, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_121 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1059, 1075, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_122 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1075, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_123 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1091, 1107, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_124 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1107, 1139, 64, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_125 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1139, 1171, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_126 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1171, 1203, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_127 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1203, 1235, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_128 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1235, 1267, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_129 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1267, 1299, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_130 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1299, 1331, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_131 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_132 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_133 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_134 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1427, 1459, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_135 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1459, 1491, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_136 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1491, 1523, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_137 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1523, 1555, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_138 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1555, 1619, 64, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_139 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1619, 1683, 64, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_140 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1683, 1747, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_141 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1747, 1811, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_142 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1811, 1875, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_143 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1875, 1939, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_144 :
    b6r1_01aababaa_odBoxOk 6
      ⟨1939, 2003, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_145 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2003, 2067, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_146 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2067, 2131, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_147 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2131, 2195, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_148 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2195, 2259, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_149 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2259, 2323, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_150 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2323, 2387, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_151 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2387, 2451, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_152 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2451, 2515, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_153 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2515, 2643, 64, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_154 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2643, 2771, 64, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_155 :
    b6r1_01aababaa_odBoxOk 6
      ⟨2771, 2899, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_156 :
    b6r1_01aababaa_odBoxOk 6
      ⟨5798, 5971, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_157 :
    b6r1_01aababaa_odBoxOk 6
      ⟨5971, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_01aababaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6
      48 1
      699 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6
      48 1
      7 1 (b6r1_01aababaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_59 <|
  hr
private theorem b6r1_01aababaa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6
      48 1
      1043 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6
      48 1
      699 64 (b6r1_01aababaa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_119 <|
  hr
private theorem b6r1_01aababaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6
      48 1
      1043 64 b6r1_01aababaa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_01aababaa_od6_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_01aababaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_01aababaa_pPos b6r1_01aababaa_pNeg b6r1_01aababaa_pPosCol b6r1_01aababaa_pNegCol
      82720 82727 223580 223590 160000 6
      48 1
      7 1 b6r1_01aababaa_od6_boxes = true :=
  b6r1_01aababaa_od6_ok_s0 <|
  b6r1_01aababaa_od6_ok_s1 <|
  b6r1_01aababaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
