/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bababCore

/-!
# Mixed Odd Chunk 6 for `[0.517,0.51735]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b4_10babab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10babab_od6_0 :
    b4_10babab_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_1 :
    b4_10babab_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_2 :
    b4_10babab_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_3 :
    b4_10babab_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_4 :
    b4_10babab_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_5 :
    b4_10babab_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_6 :
    b4_10babab_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_7 :
    b4_10babab_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_8 :
    b4_10babab_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_9 :
    b4_10babab_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_10 :
    b4_10babab_odBoxOk 6
      ⟨237, 238, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_11 :
    b4_10babab_odBoxOk 6
      ⟨476, 477, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_12 :
    b4_10babab_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_13 :
    b4_10babab_odBoxOk 6
      ⟨478, 479, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_14 :
    b4_10babab_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_15 :
    b4_10babab_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_16 :
    b4_10babab_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_17 :
    b4_10babab_odBoxOk 6
      ⟨482, 483, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_18 :
    b4_10babab_odBoxOk 6
      ⟨483, 484, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_19 :
    b4_10babab_odBoxOk 6
      ⟨484, 485, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_20 :
    b4_10babab_odBoxOk 6
      ⟨485, 486, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_21 :
    b4_10babab_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_22 :
    b4_10babab_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_23 :
    b4_10babab_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_24 :
    b4_10babab_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_25 :
    b4_10babab_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_26 :
    b4_10babab_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_27 :
    b4_10babab_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_28 :
    b4_10babab_odBoxOk 6
      ⟨493, 495, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_29 :
    b4_10babab_odBoxOk 6
      ⟨495, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_30 :
    b4_10babab_odBoxOk 6
      ⟨497, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_31 :
    b4_10babab_odBoxOk 6
      ⟨499, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_32 :
    b4_10babab_odBoxOk 6
      ⟨501, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_33 :
    b4_10babab_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_34 :
    b4_10babab_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_35 :
    b4_10babab_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_36 :
    b4_10babab_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_37 :
    b4_10babab_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_38 :
    b4_10babab_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_39 :
    b4_10babab_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_40 :
    b4_10babab_odBoxOk 6
      ⟨519, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_41 :
    b4_10babab_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_42 :
    b4_10babab_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_43 :
    b4_10babab_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_44 :
    b4_10babab_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_45 :
    b4_10babab_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_46 :
    b4_10babab_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_47 :
    b4_10babab_odBoxOk 6
      ⟨547, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_48 :
    b4_10babab_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_49 :
    b4_10babab_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_50 :
    b4_10babab_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_51 :
    b4_10babab_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_52 :
    b4_10babab_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_53 :
    b4_10babab_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_54 :
    b4_10babab_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_55 :
    b4_10babab_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_56 :
    b4_10babab_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_57 :
    b4_10babab_odBoxOk 6
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_58 :
    b4_10babab_odBoxOk 6
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_59 :
    b4_10babab_odBoxOk 6
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_60 :
    b4_10babab_odBoxOk 6
      ⟨599, 607, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_61 :
    b4_10babab_odBoxOk 6
      ⟨607, 615, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_62 :
    b4_10babab_odBoxOk 6
      ⟨615, 623, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_63 :
    b4_10babab_odBoxOk 6
      ⟨623, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_64 :
    b4_10babab_odBoxOk 6
      ⟨631, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_65 :
    b4_10babab_odBoxOk 6
      ⟨639, 647, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_66 :
    b4_10babab_odBoxOk 6
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_67 :
    b4_10babab_odBoxOk 6
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_68 :
    b4_10babab_odBoxOk 6
      ⟨663, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_69 :
    b4_10babab_odBoxOk 6
      ⟨671, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_70 :
    b4_10babab_odBoxOk 6
      ⟨679, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_71 :
    b4_10babab_odBoxOk 6
      ⟨687, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_72 :
    b4_10babab_odBoxOk 6
      ⟨695, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_73 :
    b4_10babab_odBoxOk 6
      ⟨703, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_74 :
    b4_10babab_odBoxOk 6
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_75 :
    b4_10babab_odBoxOk 6
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_76 :
    b4_10babab_odBoxOk 6
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_77 :
    b4_10babab_odBoxOk 6
      ⟨735, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_78 :
    b4_10babab_odBoxOk 6
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_79 :
    b4_10babab_odBoxOk 6
      ⟨751, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_80 :
    b4_10babab_odBoxOk 6
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_81 :
    b4_10babab_odBoxOk 6
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_82 :
    b4_10babab_odBoxOk 6
      ⟨775, 783, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_83 :
    b4_10babab_odBoxOk 6
      ⟨783, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_84 :
    b4_10babab_odBoxOk 6
      ⟨791, 799, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_85 :
    b4_10babab_odBoxOk 6
      ⟨799, 807, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_86 :
    b4_10babab_odBoxOk 6
      ⟨807, 815, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_87 :
    b4_10babab_odBoxOk 6
      ⟨815, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_88 :
    b4_10babab_odBoxOk 6
      ⟨823, 831, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_89 :
    b4_10babab_odBoxOk 6
      ⟨831, 839, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_90 :
    b4_10babab_odBoxOk 6
      ⟨839, 847, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_91 :
    b4_10babab_odBoxOk 6
      ⟨847, 855, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_92 :
    b4_10babab_odBoxOk 6
      ⟨855, 863, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_93 :
    b4_10babab_odBoxOk 6
      ⟨863, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_94 :
    b4_10babab_odBoxOk 6
      ⟨871, 879, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_95 :
    b4_10babab_odBoxOk 6
      ⟨879, 895, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_96 :
    b4_10babab_odBoxOk 6
      ⟨895, 911, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_97 :
    b4_10babab_odBoxOk 6
      ⟨911, 927, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_98 :
    b4_10babab_odBoxOk 6
      ⟨927, 943, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_99 :
    b4_10babab_odBoxOk 6
      ⟨943, 959, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_100 :
    b4_10babab_odBoxOk 6
      ⟨959, 975, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_101 :
    b4_10babab_odBoxOk 6
      ⟨975, 991, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_102 :
    b4_10babab_odBoxOk 6
      ⟨991, 1007, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_103 :
    b4_10babab_odBoxOk 6
      ⟨1007, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_104 :
    b4_10babab_odBoxOk 6
      ⟨1023, 1039, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_105 :
    b4_10babab_odBoxOk 6
      ⟨1039, 1055, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_106 :
    b4_10babab_odBoxOk 6
      ⟨1055, 1071, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_107 :
    b4_10babab_odBoxOk 6
      ⟨1071, 1087, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_108 :
    b4_10babab_odBoxOk 6
      ⟨1087, 1103, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_109 :
    b4_10babab_odBoxOk 6
      ⟨1103, 1119, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_110 :
    b4_10babab_odBoxOk 6
      ⟨1119, 1135, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_111 :
    b4_10babab_odBoxOk 6
      ⟨1135, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_112 :
    b4_10babab_odBoxOk 6
      ⟨1151, 1183, 64, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_113 :
    b4_10babab_odBoxOk 6
      ⟨1183, 1215, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_114 :
    b4_10babab_odBoxOk 6
      ⟨1215, 1247, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_115 :
    b4_10babab_odBoxOk 6
      ⟨1247, 1279, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_116 :
    b4_10babab_odBoxOk 6
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_117 :
    b4_10babab_odBoxOk 6
      ⟨1311, 1343, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_118 :
    b4_10babab_odBoxOk 6
      ⟨1343, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_119 :
    b4_10babab_odBoxOk 6
      ⟨1375, 1407, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_120 :
    b4_10babab_odBoxOk 6
      ⟨1407, 1439, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_121 :
    b4_10babab_odBoxOk 6
      ⟨1439, 1471, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_122 :
    b4_10babab_odBoxOk 6
      ⟨1471, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_123 :
    b4_10babab_odBoxOk 6
      ⟨1503, 1535, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_124 :
    b4_10babab_odBoxOk 6
      ⟨1535, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_125 :
    b4_10babab_odBoxOk 6
      ⟨1567, 1599, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_126 :
    b4_10babab_odBoxOk 6
      ⟨1599, 1631, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_127 :
    b4_10babab_odBoxOk 6
      ⟨1631, 1663, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_128 :
    b4_10babab_odBoxOk 6
      ⟨1663, 1727, 64, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_129 :
    b4_10babab_odBoxOk 6
      ⟨1727, 1791, 64, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_130 :
    b4_10babab_odBoxOk 6
      ⟨1791, 1855, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_131 :
    b4_10babab_odBoxOk 6
      ⟨1855, 1919, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_132 :
    b4_10babab_odBoxOk 6
      ⟨1919, 1983, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_133 :
    b4_10babab_odBoxOk 6
      ⟨1983, 2047, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_134 :
    b4_10babab_odBoxOk 6
      ⟨2047, 2111, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_135 :
    b4_10babab_odBoxOk 6
      ⟨2111, 2175, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_136 :
    b4_10babab_odBoxOk 6
      ⟨2175, 2239, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_137 :
    b4_10babab_odBoxOk 6
      ⟨2239, 2303, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_138 :
    b4_10babab_odBoxOk 6
      ⟨2303, 2367, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_139 :
    b4_10babab_odBoxOk 6
      ⟨2367, 2431, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_140 :
    b4_10babab_odBoxOk 6
      ⟨2431, 2495, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_141 :
    b4_10babab_odBoxOk 6
      ⟨2495, 2559, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_142 :
    b4_10babab_odBoxOk 6
      ⟨2559, 2623, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_143 :
    b4_10babab_odBoxOk 6
      ⟨2623, 2751, 64, 8, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_144 :
    b4_10babab_odBoxOk 6
      ⟨2751, 2879, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_145 :
    b4_10babab_odBoxOk 6
      ⟨5758, 5951, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_146 :
    b4_10babab_odBoxOk 6
      ⟨5951, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10babab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 6
      48 1
      599 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 6
      48 1
      7 1 (b4_10babab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_59 <|
  hr
private theorem b4_10babab_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 6
      48 1
      1407 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 6
      48 1
      599 64 (b4_10babab_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_119 <|
  hr
private theorem b4_10babab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 6
      48 1
      1407 64 b4_10babab_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10babab_od6_146 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10babab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10babab_pPos b4_10babab_pNeg b4_10babab_pPosCol b4_10babab_pNegCol
      20680 20694 54975 55000 40000 6
      48 1
      7 1 b4_10babab_od6_boxes = true :=
  b4_10babab_od6_ok_s0 <|
  b4_10babab_od6_ok_s1 <|
  b4_10babab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
