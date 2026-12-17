/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6S202Core

/-!
# Mixed Odd Chunk 6 for `[0.517,0.5177]x[1.395,1.3955]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6s2_02` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6s2_02_od6_0 :
    b6s2_02_odBoxOk 6
      ⟨56, 57, 8, 41, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_1 :
    b6s2_02_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_2 :
    b6s2_02_odBoxOk 6
      ⟨58, 59, 8, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_3 :
    b6s2_02_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_4 :
    b6s2_02_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_5 :
    b6s2_02_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_6 :
    b6s2_02_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_7 :
    b6s2_02_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_8 :
    b6s2_02_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_9 :
    b6s2_02_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_10 :
    b6s2_02_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_11 :
    b6s2_02_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_12 :
    b6s2_02_odBoxOk 6
      ⟨249, 250, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_13 :
    b6s2_02_odBoxOk 6
      ⟨500, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_14 :
    b6s2_02_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_15 :
    b6s2_02_odBoxOk 6
      ⟨502, 503, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_16 :
    b6s2_02_odBoxOk 6
      ⟨503, 504, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_17 :
    b6s2_02_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_18 :
    b6s2_02_odBoxOk 6
      ⟨505, 506, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_19 :
    b6s2_02_odBoxOk 6
      ⟨506, 507, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_20 :
    b6s2_02_odBoxOk 6
      ⟨507, 508, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_21 :
    b6s2_02_odBoxOk 6
      ⟨508, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_22 :
    b6s2_02_odBoxOk 6
      ⟨509, 511, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_23 :
    b6s2_02_odBoxOk 6
      ⟨511, 513, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_24 :
    b6s2_02_odBoxOk 6
      ⟨513, 515, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_25 :
    b6s2_02_odBoxOk 6
      ⟨515, 517, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_26 :
    b6s2_02_odBoxOk 6
      ⟨517, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_27 :
    b6s2_02_odBoxOk 6
      ⟨519, 523, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_28 :
    b6s2_02_odBoxOk 6
      ⟨523, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_29 :
    b6s2_02_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_30 :
    b6s2_02_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_31 :
    b6s2_02_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_32 :
    b6s2_02_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_33 :
    b6s2_02_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_34 :
    b6s2_02_odBoxOk 6
      ⟨547, 555, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_35 :
    b6s2_02_odBoxOk 6
      ⟨555, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_36 :
    b6s2_02_odBoxOk 6
      ⟨563, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_37 :
    b6s2_02_odBoxOk 6
      ⟨571, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_38 :
    b6s2_02_odBoxOk 6
      ⟨579, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_39 :
    b6s2_02_odBoxOk 6
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_40 :
    b6s2_02_odBoxOk 6
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_41 :
    b6s2_02_odBoxOk 6
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_42 :
    b6s2_02_odBoxOk 6
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_43 :
    b6s2_02_odBoxOk 6
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_44 :
    b6s2_02_odBoxOk 6
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_45 :
    b6s2_02_odBoxOk 6
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_46 :
    b6s2_02_odBoxOk 6
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_47 :
    b6s2_02_odBoxOk 6
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_48 :
    b6s2_02_odBoxOk 6
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_49 :
    b6s2_02_odBoxOk 6
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_50 :
    b6s2_02_odBoxOk 6
      ⟨675, 683, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_51 :
    b6s2_02_odBoxOk 6
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_52 :
    b6s2_02_odBoxOk 6
      ⟨691, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_53 :
    b6s2_02_odBoxOk 6
      ⟨699, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_54 :
    b6s2_02_odBoxOk 6
      ⟨707, 715, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_55 :
    b6s2_02_odBoxOk 6
      ⟨715, 723, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_56 :
    b6s2_02_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_57 :
    b6s2_02_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_58 :
    b6s2_02_odBoxOk 6
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_59 :
    b6s2_02_odBoxOk 6
      ⟨735, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_60 :
    b6s2_02_odBoxOk 6
      ⟨739, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_61 :
    b6s2_02_odBoxOk 6
      ⟨743, 747, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_62 :
    b6s2_02_odBoxOk 6
      ⟨747, 751, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_63 :
    b6s2_02_odBoxOk 6
      ⟨751, 755, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_64 :
    b6s2_02_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_65 :
    b6s2_02_odBoxOk 6
      ⟨759, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_66 :
    b6s2_02_odBoxOk 6
      ⟨763, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_67 :
    b6s2_02_odBoxOk 6
      ⟨767, 771, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_68 :
    b6s2_02_odBoxOk 6
      ⟨771, 773, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_69 :
    b6s2_02_odBoxOk 6
      ⟨773, 775, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_70 :
    b6s2_02_odBoxOk 6
      ⟨775, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_71 :
    b6s2_02_odBoxOk 6
      ⟨777, 779, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_72 :
    b6s2_02_odBoxOk 6
      ⟨779, 781, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_73 :
    b6s2_02_odBoxOk 6
      ⟨781, 783, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_74 :
    b6s2_02_odBoxOk 6
      ⟨783, 785, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_75 :
    b6s2_02_odBoxOk 6
      ⟨785, 787, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_76 :
    b6s2_02_odBoxOk 6
      ⟨787, 791, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_77 :
    b6s2_02_odBoxOk 6
      ⟨791, 795, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_78 :
    b6s2_02_odBoxOk 6
      ⟨795, 799, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_79 :
    b6s2_02_odBoxOk 6
      ⟨799, 803, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_80 :
    b6s2_02_odBoxOk 6
      ⟨803, 807, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_81 :
    b6s2_02_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_82 :
    b6s2_02_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_83 :
    b6s2_02_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_84 :
    b6s2_02_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_85 :
    b6s2_02_odBoxOk 6
      ⟨823, 831, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_86 :
    b6s2_02_odBoxOk 6
      ⟨831, 839, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_87 :
    b6s2_02_odBoxOk 6
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_88 :
    b6s2_02_odBoxOk 6
      ⟨847, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_89 :
    b6s2_02_odBoxOk 6
      ⟨855, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_90 :
    b6s2_02_odBoxOk 6
      ⟨863, 871, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_91 :
    b6s2_02_odBoxOk 6
      ⟨871, 879, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_92 :
    b6s2_02_odBoxOk 6
      ⟨879, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_93 :
    b6s2_02_odBoxOk 6
      ⟨887, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_94 :
    b6s2_02_odBoxOk 6
      ⟨895, 911, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_95 :
    b6s2_02_odBoxOk 6
      ⟨911, 927, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_96 :
    b6s2_02_odBoxOk 6
      ⟨927, 943, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_97 :
    b6s2_02_odBoxOk 6
      ⟨943, 959, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_98 :
    b6s2_02_odBoxOk 6
      ⟨959, 975, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_99 :
    b6s2_02_odBoxOk 6
      ⟨975, 991, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_100 :
    b6s2_02_odBoxOk 6
      ⟨991, 1007, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_101 :
    b6s2_02_odBoxOk 6
      ⟨1007, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_102 :
    b6s2_02_odBoxOk 6
      ⟨1023, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_103 :
    b6s2_02_odBoxOk 6
      ⟨1039, 1055, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_104 :
    b6s2_02_odBoxOk 6
      ⟨1055, 1071, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_105 :
    b6s2_02_odBoxOk 6
      ⟨1071, 1103, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_106 :
    b6s2_02_odBoxOk 6
      ⟨1103, 1135, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_107 :
    b6s2_02_odBoxOk 6
      ⟨1135, 1167, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_108 :
    b6s2_02_odBoxOk 6
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_109 :
    b6s2_02_odBoxOk 6
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_110 :
    b6s2_02_odBoxOk 6
      ⟨1231, 1263, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_111 :
    b6s2_02_odBoxOk 6
      ⟨1263, 1295, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_112 :
    b6s2_02_odBoxOk 6
      ⟨1295, 1327, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_113 :
    b6s2_02_odBoxOk 6
      ⟨1327, 1359, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_114 :
    b6s2_02_odBoxOk 6
      ⟨1359, 1391, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_115 :
    b6s2_02_odBoxOk 6
      ⟨1391, 1423, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_116 :
    b6s2_02_odBoxOk 6
      ⟨1423, 1455, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_117 :
    b6s2_02_odBoxOk 6
      ⟨1455, 1487, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_118 :
    b6s2_02_odBoxOk 6
      ⟨1487, 1551, 64, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_119 :
    b6s2_02_odBoxOk 6
      ⟨1551, 1615, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_120 :
    b6s2_02_odBoxOk 6
      ⟨1615, 1679, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_121 :
    b6s2_02_odBoxOk 6
      ⟨1679, 1743, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_122 :
    b6s2_02_odBoxOk 6
      ⟨1743, 1807, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_123 :
    b6s2_02_odBoxOk 6
      ⟨1807, 1871, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_124 :
    b6s2_02_odBoxOk 6
      ⟨1871, 1935, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_125 :
    b6s2_02_odBoxOk 6
      ⟨1935, 1999, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_126 :
    b6s2_02_odBoxOk 6
      ⟨1999, 2063, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_127 :
    b6s2_02_odBoxOk 6
      ⟨2063, 2127, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_128 :
    b6s2_02_odBoxOk 6
      ⟨2127, 2191, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_129 :
    b6s2_02_odBoxOk 6
      ⟨2191, 2255, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_130 :
    b6s2_02_odBoxOk 6
      ⟨2255, 2319, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_131 :
    b6s2_02_odBoxOk 6
      ⟨2319, 2383, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_132 :
    b6s2_02_odBoxOk 6
      ⟨2383, 2511, 64, 11, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_133 :
    b6s2_02_odBoxOk 6
      ⟨2511, 2639, 64, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_134 :
    b6s2_02_odBoxOk 6
      ⟨2639, 2767, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_135 :
    b6s2_02_odBoxOk 6
      ⟨2767, 2895, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_136 :
    b6s2_02_odBoxOk 6
      ⟨5790, 5967, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_137 :
    b6s2_02_odBoxOk 6
      ⟨5967, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6s2_02_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6
      48 1
      739 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6
      48 1
      7 1 (b6s2_02_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_59 <|
  hr
private theorem b6s2_02_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6
      48 1
      1615 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6
      48 1
      739 64 (b6s2_02_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_119 <|
  hr
private theorem b6s2_02_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6
      48 1
      1615 64 b6s2_02_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6s2_02_od6_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6s2_02_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6s2_02_pPos b6s2_02_pNeg b6s2_02_pPosCol b6s2_02_pNegCol
      5170 5177 13950 13955 10000 6
      48 1
      7 1 b6s2_02_od6_boxes = true :=
  b6s2_02_od6_ok_s0 <|
  b6s2_02_od6_ok_s1 <|
  b6s2_02_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
