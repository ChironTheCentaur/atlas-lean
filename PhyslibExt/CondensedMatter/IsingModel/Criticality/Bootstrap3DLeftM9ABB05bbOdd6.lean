/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB05bbCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.381094,1.381875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9abb_05bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_05bb_od6_0 :
    m9abb_05bb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_1 :
    m9abb_05bb_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_2 :
    m9abb_05bb_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_3 :
    m9abb_05bb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_4 :
    m9abb_05bb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_5 :
    m9abb_05bb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_6 :
    m9abb_05bb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_7 :
    m9abb_05bb_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_8 :
    m9abb_05bb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_9 :
    m9abb_05bb_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_10 :
    m9abb_05bb_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_11 :
    m9abb_05bb_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_12 :
    m9abb_05bb_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_13 :
    m9abb_05bb_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_14 :
    m9abb_05bb_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_15 :
    m9abb_05bb_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_16 :
    m9abb_05bb_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_17 :
    m9abb_05bb_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_18 :
    m9abb_05bb_odBoxOk 6
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_19 :
    m9abb_05bb_odBoxOk 6
      ⟨497, 498, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_20 :
    m9abb_05bb_odBoxOk 6
      ⟨996, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_21 :
    m9abb_05bb_odBoxOk 6
      ⟨997, 998, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_22 :
    m9abb_05bb_odBoxOk 6
      ⟨998, 999, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_23 :
    m9abb_05bb_odBoxOk 6
      ⟨999, 1000, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_24 :
    m9abb_05bb_odBoxOk 6
      ⟨500, 501, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_25 :
    m9abb_05bb_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_26 :
    m9abb_05bb_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_27 :
    m9abb_05bb_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_28 :
    m9abb_05bb_odBoxOk 6
      ⟨504, 505, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_29 :
    m9abb_05bb_odBoxOk 6
      ⟨505, 507, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_30 :
    m9abb_05bb_odBoxOk 6
      ⟨507, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_31 :
    m9abb_05bb_odBoxOk 6
      ⟨509, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_32 :
    m9abb_05bb_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_33 :
    m9abb_05bb_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_34 :
    m9abb_05bb_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_35 :
    m9abb_05bb_odBoxOk 6
      ⟨519, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_36 :
    m9abb_05bb_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_37 :
    m9abb_05bb_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_38 :
    m9abb_05bb_odBoxOk 6
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_39 :
    m9abb_05bb_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_40 :
    m9abb_05bb_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_41 :
    m9abb_05bb_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_42 :
    m9abb_05bb_odBoxOk 6
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_43 :
    m9abb_05bb_odBoxOk 6
      ⟨551, 559, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_44 :
    m9abb_05bb_odBoxOk 6
      ⟨559, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_45 :
    m9abb_05bb_odBoxOk 6
      ⟨567, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_46 :
    m9abb_05bb_odBoxOk 6
      ⟨575, 583, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_47 :
    m9abb_05bb_odBoxOk 6
      ⟨583, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_48 :
    m9abb_05bb_odBoxOk 6
      ⟨591, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_49 :
    m9abb_05bb_odBoxOk 6
      ⟨599, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_50 :
    m9abb_05bb_odBoxOk 6
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_51 :
    m9abb_05bb_odBoxOk 6
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_52 :
    m9abb_05bb_odBoxOk 6
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_53 :
    m9abb_05bb_odBoxOk 6
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_54 :
    m9abb_05bb_odBoxOk 6
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_55 :
    m9abb_05bb_odBoxOk 6
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_56 :
    m9abb_05bb_odBoxOk 6
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_57 :
    m9abb_05bb_odBoxOk 6
      ⟨663, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_58 :
    m9abb_05bb_odBoxOk 6
      ⟨671, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_59 :
    m9abb_05bb_odBoxOk 6
      ⟨679, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_60 :
    m9abb_05bb_odBoxOk 6
      ⟨687, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_61 :
    m9abb_05bb_odBoxOk 6
      ⟨695, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_62 :
    m9abb_05bb_odBoxOk 6
      ⟨703, 711, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_63 :
    m9abb_05bb_odBoxOk 6
      ⟨711, 719, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_64 :
    m9abb_05bb_odBoxOk 6
      ⟨719, 727, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_65 :
    m9abb_05bb_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_66 :
    m9abb_05bb_odBoxOk 6
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_67 :
    m9abb_05bb_odBoxOk 6
      ⟨735, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_68 :
    m9abb_05bb_odBoxOk 6
      ⟨739, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_69 :
    m9abb_05bb_odBoxOk 6
      ⟨743, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_70 :
    m9abb_05bb_odBoxOk 6
      ⟨747, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_71 :
    m9abb_05bb_odBoxOk 6
      ⟨751, 755, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_72 :
    m9abb_05bb_odBoxOk 6
      ⟨755, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_73 :
    m9abb_05bb_odBoxOk 6
      ⟨759, 763, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_74 :
    m9abb_05bb_odBoxOk 6
      ⟨763, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_75 :
    m9abb_05bb_odBoxOk 6
      ⟨767, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_76 :
    m9abb_05bb_odBoxOk 6
      ⟨771, 775, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_77 :
    m9abb_05bb_odBoxOk 6
      ⟨775, 779, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_78 :
    m9abb_05bb_odBoxOk 6
      ⟨779, 783, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_79 :
    m9abb_05bb_odBoxOk 6
      ⟨783, 787, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_80 :
    m9abb_05bb_odBoxOk 6
      ⟨787, 791, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_81 :
    m9abb_05bb_odBoxOk 6
      ⟨791, 795, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_82 :
    m9abb_05bb_odBoxOk 6
      ⟨795, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_83 :
    m9abb_05bb_odBoxOk 6
      ⟨799, 803, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_84 :
    m9abb_05bb_odBoxOk 6
      ⟨803, 807, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_85 :
    m9abb_05bb_odBoxOk 6
      ⟨807, 811, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_86 :
    m9abb_05bb_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_87 :
    m9abb_05bb_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_88 :
    m9abb_05bb_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_89 :
    m9abb_05bb_odBoxOk 6
      ⟨823, 831, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_90 :
    m9abb_05bb_odBoxOk 6
      ⟨831, 839, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_91 :
    m9abb_05bb_odBoxOk 6
      ⟨839, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_92 :
    m9abb_05bb_odBoxOk 6
      ⟨847, 855, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_93 :
    m9abb_05bb_odBoxOk 6
      ⟨855, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_94 :
    m9abb_05bb_odBoxOk 6
      ⟨863, 871, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_95 :
    m9abb_05bb_odBoxOk 6
      ⟨871, 879, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_96 :
    m9abb_05bb_odBoxOk 6
      ⟨879, 887, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_97 :
    m9abb_05bb_odBoxOk 6
      ⟨887, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_98 :
    m9abb_05bb_odBoxOk 6
      ⟨895, 903, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_99 :
    m9abb_05bb_odBoxOk 6
      ⟨903, 919, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_100 :
    m9abb_05bb_odBoxOk 6
      ⟨919, 935, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_101 :
    m9abb_05bb_odBoxOk 6
      ⟨935, 951, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_102 :
    m9abb_05bb_odBoxOk 6
      ⟨951, 967, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_103 :
    m9abb_05bb_odBoxOk 6
      ⟨967, 983, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_104 :
    m9abb_05bb_odBoxOk 6
      ⟨983, 999, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_105 :
    m9abb_05bb_odBoxOk 6
      ⟨999, 1015, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_106 :
    m9abb_05bb_odBoxOk 6
      ⟨1015, 1031, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_107 :
    m9abb_05bb_odBoxOk 6
      ⟨1031, 1047, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_108 :
    m9abb_05bb_odBoxOk 6
      ⟨1047, 1063, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_109 :
    m9abb_05bb_odBoxOk 6
      ⟨1063, 1079, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_110 :
    m9abb_05bb_odBoxOk 6
      ⟨1079, 1111, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_111 :
    m9abb_05bb_odBoxOk 6
      ⟨1111, 1143, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_112 :
    m9abb_05bb_odBoxOk 6
      ⟨1143, 1175, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_113 :
    m9abb_05bb_odBoxOk 6
      ⟨1175, 1207, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_114 :
    m9abb_05bb_odBoxOk 6
      ⟨1207, 1239, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_115 :
    m9abb_05bb_odBoxOk 6
      ⟨1239, 1271, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_116 :
    m9abb_05bb_odBoxOk 6
      ⟨1271, 1303, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_117 :
    m9abb_05bb_odBoxOk 6
      ⟨1303, 1335, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_118 :
    m9abb_05bb_odBoxOk 6
      ⟨1335, 1367, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_119 :
    m9abb_05bb_odBoxOk 6
      ⟨1367, 1399, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_120 :
    m9abb_05bb_odBoxOk 6
      ⟨1399, 1431, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_121 :
    m9abb_05bb_odBoxOk 6
      ⟨1431, 1463, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_122 :
    m9abb_05bb_odBoxOk 6
      ⟨1463, 1527, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_123 :
    m9abb_05bb_odBoxOk 6
      ⟨1527, 1591, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_124 :
    m9abb_05bb_odBoxOk 6
      ⟨1591, 1655, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_125 :
    m9abb_05bb_odBoxOk 6
      ⟨1655, 1719, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_126 :
    m9abb_05bb_odBoxOk 6
      ⟨1719, 1783, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_127 :
    m9abb_05bb_odBoxOk 6
      ⟨1783, 1847, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_128 :
    m9abb_05bb_odBoxOk 6
      ⟨1847, 1911, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_129 :
    m9abb_05bb_odBoxOk 6
      ⟨1911, 1975, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_130 :
    m9abb_05bb_odBoxOk 6
      ⟨1975, 2039, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_131 :
    m9abb_05bb_odBoxOk 6
      ⟨2039, 2103, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_132 :
    m9abb_05bb_odBoxOk 6
      ⟨2103, 2167, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_133 :
    m9abb_05bb_odBoxOk 6
      ⟨2167, 2231, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_134 :
    m9abb_05bb_odBoxOk 6
      ⟨2231, 2295, 64, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_135 :
    m9abb_05bb_odBoxOk 6
      ⟨2295, 2423, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_136 :
    m9abb_05bb_odBoxOk 6
      ⟨2423, 2551, 64, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_137 :
    m9abb_05bb_odBoxOk 6
      ⟨2551, 2679, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_138 :
    m9abb_05bb_odBoxOk 6
      ⟨2679, 2807, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_139 :
    m9abb_05bb_odBoxOk 6
      ⟨2807, 2935, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_140 :
    m9abb_05bb_odBoxOk 6
      ⟨2935, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_05bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6
      48 1
      687 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6
      48 1
      7 1 (m9abb_05bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_59 <|
  hr
private theorem m9abb_05bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6
      48 1
      1399 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6
      48 1
      687 64 (m9abb_05bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_119 <|
  hr
private theorem m9abb_05bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6
      48 1
      1399 64 m9abb_05bb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_05bb_od6_140 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_05bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_05bb_pPos m9abb_05bb_pNeg m9abb_05bb_pPosCol m9abb_05bb_pNegCol
      16528 16544 44195 44220 32000 6
      48 1
      7 1 m9abb_05bb_od6_boxes = true :=
  m9abb_05bb_od6_ok_s0 <|
  m9abb_05bb_od6_ok_s1 <|
  m9abb_05bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
