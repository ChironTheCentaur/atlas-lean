/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B15bbabaCore

/-!
# Mixed Odd Chunk 6 for `[0.515,0.51525]x[1.359375,1.36]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m8b_15bbaba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_15bbaba_od6_0 :
    m8b_15bbaba_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_1 :
    m8b_15bbaba_odBoxOk 6
      ⟨113, 114, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_2 :
    m8b_15bbaba_odBoxOk 6
      ⟨114, 115, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_3 :
    m8b_15bbaba_odBoxOk 6
      ⟨230, 231, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_4 :
    m8b_15bbaba_odBoxOk 6
      ⟨231, 232, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_5 :
    m8b_15bbaba_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_6 :
    m8b_15bbaba_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_7 :
    m8b_15bbaba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_8 :
    m8b_15bbaba_odBoxOk 6
      ⟨235, 236, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_9 :
    m8b_15bbaba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_10 :
    m8b_15bbaba_odBoxOk 6
      ⟨237, 238, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_11 :
    m8b_15bbaba_odBoxOk 6
      ⟨238, 239, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_12 :
    m8b_15bbaba_odBoxOk 6
      ⟨478, 479, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_13 :
    m8b_15bbaba_odBoxOk 6
      ⟨479, 480, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_14 :
    m8b_15bbaba_odBoxOk 6
      ⟨480, 481, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_15 :
    m8b_15bbaba_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_16 :
    m8b_15bbaba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_17 :
    m8b_15bbaba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_18 :
    m8b_15bbaba_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_19 :
    m8b_15bbaba_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_20 :
    m8b_15bbaba_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_21 :
    m8b_15bbaba_odBoxOk 6
      ⟨487, 488, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_22 :
    m8b_15bbaba_odBoxOk 6
      ⟨488, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_23 :
    m8b_15bbaba_odBoxOk 6
      ⟨489, 490, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_24 :
    m8b_15bbaba_odBoxOk 6
      ⟨490, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_25 :
    m8b_15bbaba_odBoxOk 6
      ⟨491, 492, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_26 :
    m8b_15bbaba_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_27 :
    m8b_15bbaba_odBoxOk 6
      ⟨493, 495, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_28 :
    m8b_15bbaba_odBoxOk 6
      ⟨495, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_29 :
    m8b_15bbaba_odBoxOk 6
      ⟨497, 499, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_30 :
    m8b_15bbaba_odBoxOk 6
      ⟨499, 501, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_31 :
    m8b_15bbaba_odBoxOk 6
      ⟨501, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_32 :
    m8b_15bbaba_odBoxOk 6
      ⟨503, 505, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_33 :
    m8b_15bbaba_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_34 :
    m8b_15bbaba_odBoxOk 6
      ⟨507, 509, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_35 :
    m8b_15bbaba_odBoxOk 6
      ⟨509, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_36 :
    m8b_15bbaba_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_37 :
    m8b_15bbaba_odBoxOk 6
      ⟨513, 515, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_38 :
    m8b_15bbaba_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_39 :
    m8b_15bbaba_odBoxOk 6
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_40 :
    m8b_15bbaba_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_41 :
    m8b_15bbaba_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_42 :
    m8b_15bbaba_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_43 :
    m8b_15bbaba_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_44 :
    m8b_15bbaba_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_45 :
    m8b_15bbaba_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_46 :
    m8b_15bbaba_odBoxOk 6
      ⟨547, 551, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_47 :
    m8b_15bbaba_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_48 :
    m8b_15bbaba_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_49 :
    m8b_15bbaba_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_50 :
    m8b_15bbaba_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_51 :
    m8b_15bbaba_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_52 :
    m8b_15bbaba_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_53 :
    m8b_15bbaba_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_54 :
    m8b_15bbaba_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_55 :
    m8b_15bbaba_odBoxOk 6
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_56 :
    m8b_15bbaba_odBoxOk 6
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_57 :
    m8b_15bbaba_odBoxOk 6
      ⟨591, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_58 :
    m8b_15bbaba_odBoxOk 6
      ⟨595, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_59 :
    m8b_15bbaba_odBoxOk 6
      ⟨599, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_60 :
    m8b_15bbaba_odBoxOk 6
      ⟨603, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_61 :
    m8b_15bbaba_odBoxOk 6
      ⟨607, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_62 :
    m8b_15bbaba_odBoxOk 6
      ⟨611, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_63 :
    m8b_15bbaba_odBoxOk 6
      ⟨615, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_64 :
    m8b_15bbaba_odBoxOk 6
      ⟨619, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_65 :
    m8b_15bbaba_odBoxOk 6
      ⟨623, 631, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_66 :
    m8b_15bbaba_odBoxOk 6
      ⟨631, 639, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_67 :
    m8b_15bbaba_odBoxOk 6
      ⟨639, 647, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_68 :
    m8b_15bbaba_odBoxOk 6
      ⟨647, 655, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_69 :
    m8b_15bbaba_odBoxOk 6
      ⟨655, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_70 :
    m8b_15bbaba_odBoxOk 6
      ⟨663, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_71 :
    m8b_15bbaba_odBoxOk 6
      ⟨671, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_72 :
    m8b_15bbaba_odBoxOk 6
      ⟨679, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_73 :
    m8b_15bbaba_odBoxOk 6
      ⟨687, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_74 :
    m8b_15bbaba_odBoxOk 6
      ⟨695, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_75 :
    m8b_15bbaba_odBoxOk 6
      ⟨703, 711, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_76 :
    m8b_15bbaba_odBoxOk 6
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_77 :
    m8b_15bbaba_odBoxOk 6
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_78 :
    m8b_15bbaba_odBoxOk 6
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_79 :
    m8b_15bbaba_odBoxOk 6
      ⟨735, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_80 :
    m8b_15bbaba_odBoxOk 6
      ⟨743, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_81 :
    m8b_15bbaba_odBoxOk 6
      ⟨751, 759, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_82 :
    m8b_15bbaba_odBoxOk 6
      ⟨759, 767, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_83 :
    m8b_15bbaba_odBoxOk 6
      ⟨767, 775, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_84 :
    m8b_15bbaba_odBoxOk 6
      ⟨775, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_85 :
    m8b_15bbaba_odBoxOk 6
      ⟨783, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_86 :
    m8b_15bbaba_odBoxOk 6
      ⟨791, 799, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_87 :
    m8b_15bbaba_odBoxOk 6
      ⟨799, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_88 :
    m8b_15bbaba_odBoxOk 6
      ⟨807, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_89 :
    m8b_15bbaba_odBoxOk 6
      ⟨815, 823, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_90 :
    m8b_15bbaba_odBoxOk 6
      ⟨823, 831, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_91 :
    m8b_15bbaba_odBoxOk 6
      ⟨831, 839, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_92 :
    m8b_15bbaba_odBoxOk 6
      ⟨839, 847, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_93 :
    m8b_15bbaba_odBoxOk 6
      ⟨847, 855, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_94 :
    m8b_15bbaba_odBoxOk 6
      ⟨855, 863, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_95 :
    m8b_15bbaba_odBoxOk 6
      ⟨863, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_96 :
    m8b_15bbaba_odBoxOk 6
      ⟨871, 879, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_97 :
    m8b_15bbaba_odBoxOk 6
      ⟨879, 887, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_98 :
    m8b_15bbaba_odBoxOk 6
      ⟨887, 895, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_99 :
    m8b_15bbaba_odBoxOk 6
      ⟨895, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_100 :
    m8b_15bbaba_odBoxOk 6
      ⟨903, 919, 64, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_101 :
    m8b_15bbaba_odBoxOk 6
      ⟨919, 935, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_102 :
    m8b_15bbaba_odBoxOk 6
      ⟨935, 951, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_103 :
    m8b_15bbaba_odBoxOk 6
      ⟨951, 967, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_104 :
    m8b_15bbaba_odBoxOk 6
      ⟨967, 983, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_105 :
    m8b_15bbaba_odBoxOk 6
      ⟨983, 999, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_106 :
    m8b_15bbaba_odBoxOk 6
      ⟨999, 1015, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_107 :
    m8b_15bbaba_odBoxOk 6
      ⟨1015, 1031, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_108 :
    m8b_15bbaba_odBoxOk 6
      ⟨1031, 1047, 64, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_109 :
    m8b_15bbaba_odBoxOk 6
      ⟨1047, 1063, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_110 :
    m8b_15bbaba_odBoxOk 6
      ⟨1063, 1079, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_111 :
    m8b_15bbaba_odBoxOk 6
      ⟨1079, 1095, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_112 :
    m8b_15bbaba_odBoxOk 6
      ⟨1095, 1111, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_113 :
    m8b_15bbaba_odBoxOk 6
      ⟨1111, 1127, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_114 :
    m8b_15bbaba_odBoxOk 6
      ⟨1127, 1143, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_115 :
    m8b_15bbaba_odBoxOk 6
      ⟨1143, 1159, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_116 :
    m8b_15bbaba_odBoxOk 6
      ⟨1159, 1191, 64, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_117 :
    m8b_15bbaba_odBoxOk 6
      ⟨1191, 1223, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_118 :
    m8b_15bbaba_odBoxOk 6
      ⟨1223, 1255, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_119 :
    m8b_15bbaba_odBoxOk 6
      ⟨1255, 1287, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_120 :
    m8b_15bbaba_odBoxOk 6
      ⟨1287, 1319, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_121 :
    m8b_15bbaba_odBoxOk 6
      ⟨1319, 1351, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_122 :
    m8b_15bbaba_odBoxOk 6
      ⟨1351, 1383, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_123 :
    m8b_15bbaba_odBoxOk 6
      ⟨1383, 1415, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_124 :
    m8b_15bbaba_odBoxOk 6
      ⟨1415, 1447, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_125 :
    m8b_15bbaba_odBoxOk 6
      ⟨1447, 1479, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_126 :
    m8b_15bbaba_odBoxOk 6
      ⟨1479, 1511, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_127 :
    m8b_15bbaba_odBoxOk 6
      ⟨1511, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_128 :
    m8b_15bbaba_odBoxOk 6
      ⟨1543, 1575, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_129 :
    m8b_15bbaba_odBoxOk 6
      ⟨1575, 1607, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_130 :
    m8b_15bbaba_odBoxOk 6
      ⟨1607, 1639, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_131 :
    m8b_15bbaba_odBoxOk 6
      ⟨1639, 1671, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_132 :
    m8b_15bbaba_odBoxOk 6
      ⟨1671, 1735, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_133 :
    m8b_15bbaba_odBoxOk 6
      ⟨1735, 1799, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_134 :
    m8b_15bbaba_odBoxOk 6
      ⟨1799, 1863, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_135 :
    m8b_15bbaba_odBoxOk 6
      ⟨1863, 1927, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_136 :
    m8b_15bbaba_odBoxOk 6
      ⟨1927, 1991, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_137 :
    m8b_15bbaba_odBoxOk 6
      ⟨1991, 2055, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_138 :
    m8b_15bbaba_odBoxOk 6
      ⟨2055, 2119, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_139 :
    m8b_15bbaba_odBoxOk 6
      ⟨2119, 2183, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_140 :
    m8b_15bbaba_odBoxOk 6
      ⟨2183, 2247, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_141 :
    m8b_15bbaba_odBoxOk 6
      ⟨2247, 2311, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_142 :
    m8b_15bbaba_odBoxOk 6
      ⟨2311, 2375, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_143 :
    m8b_15bbaba_odBoxOk 6
      ⟨2375, 2439, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_144 :
    m8b_15bbaba_odBoxOk 6
      ⟨2439, 2503, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_145 :
    m8b_15bbaba_odBoxOk 6
      ⟨2503, 2567, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_146 :
    m8b_15bbaba_odBoxOk 6
      ⟨2567, 2631, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_147 :
    m8b_15bbaba_odBoxOk 6
      ⟨2631, 2759, 64, 7, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_148 :
    m8b_15bbaba_odBoxOk 6
      ⟨2759, 2887, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_149 :
    m8b_15bbaba_odBoxOk 6
      ⟨5774, 5959, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_150 :
    m8b_15bbaba_odBoxOk 6
      ⟨5959, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_15bbaba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 6
      48 1
      603 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 6
      48 1
      7 1 (m8b_15bbaba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_59 <|
  hr
private theorem m8b_15bbaba_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 6
      48 1
      1287 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 6
      48 1
      603 64 (m8b_15bbaba_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_119 <|
  hr
private theorem m8b_15bbaba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 6
      48 1
      1287 64 m8b_15bbaba_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_15bbaba_od6_150 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_15bbaba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_15bbaba_pPos m8b_15bbaba_pNeg m8b_15bbaba_pPosCol m8b_15bbaba_pNegCol
      4120 4122 10875 10880 8000 6
      48 1
      7 1 m8b_15bbaba_od6_boxes = true :=
  m8b_15bbaba_od6_ok_s0 <|
  m8b_15bbaba_od6_ok_s1 <|
  m8b_15bbaba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
