/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BM01bbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.38775,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5bm_01bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bm_01bb_od6_0 :
    b5bm_01bb_odBoxOk 6
      ⟨112, 113, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_1 :
    b5bm_01bb_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_2 :
    b5bm_01bb_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_3 :
    b5bm_01bb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_4 :
    b5bm_01bb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_5 :
    b5bm_01bb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_6 :
    b5bm_01bb_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_7 :
    b5bm_01bb_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_8 :
    b5bm_01bb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_9 :
    b5bm_01bb_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_10 :
    b5bm_01bb_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_11 :
    b5bm_01bb_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_12 :
    b5bm_01bb_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_13 :
    b5bm_01bb_odBoxOk 6
      ⟨490, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_14 :
    b5bm_01bb_odBoxOk 6
      ⟨491, 492, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_15 :
    b5bm_01bb_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_16 :
    b5bm_01bb_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_17 :
    b5bm_01bb_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_18 :
    b5bm_01bb_odBoxOk 6
      ⟨495, 496, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_19 :
    b5bm_01bb_odBoxOk 6
      ⟨992, 993, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_20 :
    b5bm_01bb_odBoxOk 6
      ⟨993, 994, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_21 :
    b5bm_01bb_odBoxOk 6
      ⟨994, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_22 :
    b5bm_01bb_odBoxOk 6
      ⟨995, 996, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_23 :
    b5bm_01bb_odBoxOk 6
      ⟨996, 997, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_24 :
    b5bm_01bb_odBoxOk 6
      ⟨997, 998, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_25 :
    b5bm_01bb_odBoxOk 6
      ⟨998, 999, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_26 :
    b5bm_01bb_odBoxOk 6
      ⟨999, 1000, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_27 :
    b5bm_01bb_odBoxOk 6
      ⟨500, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_28 :
    b5bm_01bb_odBoxOk 6
      ⟨501, 502, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_29 :
    b5bm_01bb_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_30 :
    b5bm_01bb_odBoxOk 6
      ⟨503, 504, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_31 :
    b5bm_01bb_odBoxOk 6
      ⟨504, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_32 :
    b5bm_01bb_odBoxOk 6
      ⟨505, 507, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_33 :
    b5bm_01bb_odBoxOk 6
      ⟨507, 509, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_34 :
    b5bm_01bb_odBoxOk 6
      ⟨509, 511, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_35 :
    b5bm_01bb_odBoxOk 6
      ⟨511, 513, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_36 :
    b5bm_01bb_odBoxOk 6
      ⟨513, 515, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_37 :
    b5bm_01bb_odBoxOk 6
      ⟨515, 517, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_38 :
    b5bm_01bb_odBoxOk 6
      ⟨517, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_39 :
    b5bm_01bb_odBoxOk 6
      ⟨519, 523, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_40 :
    b5bm_01bb_odBoxOk 6
      ⟨523, 527, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_41 :
    b5bm_01bb_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_42 :
    b5bm_01bb_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_43 :
    b5bm_01bb_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_44 :
    b5bm_01bb_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_45 :
    b5bm_01bb_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_46 :
    b5bm_01bb_odBoxOk 6
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_47 :
    b5bm_01bb_odBoxOk 6
      ⟨551, 555, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_48 :
    b5bm_01bb_odBoxOk 6
      ⟨555, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_49 :
    b5bm_01bb_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_50 :
    b5bm_01bb_odBoxOk 6
      ⟨563, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_51 :
    b5bm_01bb_odBoxOk 6
      ⟨567, 571, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_52 :
    b5bm_01bb_odBoxOk 6
      ⟨571, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_53 :
    b5bm_01bb_odBoxOk 6
      ⟨575, 579, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_54 :
    b5bm_01bb_odBoxOk 6
      ⟨579, 583, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_55 :
    b5bm_01bb_odBoxOk 6
      ⟨583, 591, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_56 :
    b5bm_01bb_odBoxOk 6
      ⟨591, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_57 :
    b5bm_01bb_odBoxOk 6
      ⟨599, 607, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_58 :
    b5bm_01bb_odBoxOk 6
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_59 :
    b5bm_01bb_odBoxOk 6
      ⟨615, 623, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_60 :
    b5bm_01bb_odBoxOk 6
      ⟨623, 631, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_61 :
    b5bm_01bb_odBoxOk 6
      ⟨631, 639, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_62 :
    b5bm_01bb_odBoxOk 6
      ⟨639, 647, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_63 :
    b5bm_01bb_odBoxOk 6
      ⟨647, 655, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_64 :
    b5bm_01bb_odBoxOk 6
      ⟨655, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_65 :
    b5bm_01bb_odBoxOk 6
      ⟨663, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_66 :
    b5bm_01bb_odBoxOk 6
      ⟨671, 679, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_67 :
    b5bm_01bb_odBoxOk 6
      ⟨679, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_68 :
    b5bm_01bb_odBoxOk 6
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_69 :
    b5bm_01bb_odBoxOk 6
      ⟨691, 695, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_70 :
    b5bm_01bb_odBoxOk 6
      ⟨695, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_71 :
    b5bm_01bb_odBoxOk 6
      ⟨699, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_72 :
    b5bm_01bb_odBoxOk 6
      ⟨703, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_73 :
    b5bm_01bb_odBoxOk 6
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_74 :
    b5bm_01bb_odBoxOk 6
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_75 :
    b5bm_01bb_odBoxOk 6
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_76 :
    b5bm_01bb_odBoxOk 6
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_77 :
    b5bm_01bb_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_78 :
    b5bm_01bb_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_79 :
    b5bm_01bb_odBoxOk 6
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_80 :
    b5bm_01bb_odBoxOk 6
      ⟨735, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_81 :
    b5bm_01bb_odBoxOk 6
      ⟨739, 743, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_82 :
    b5bm_01bb_odBoxOk 6
      ⟨743, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_83 :
    b5bm_01bb_odBoxOk 6
      ⟨747, 751, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_84 :
    b5bm_01bb_odBoxOk 6
      ⟨751, 755, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_85 :
    b5bm_01bb_odBoxOk 6
      ⟨755, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_86 :
    b5bm_01bb_odBoxOk 6
      ⟨759, 763, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_87 :
    b5bm_01bb_odBoxOk 6
      ⟨763, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_88 :
    b5bm_01bb_odBoxOk 6
      ⟨767, 771, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_89 :
    b5bm_01bb_odBoxOk 6
      ⟨771, 775, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_90 :
    b5bm_01bb_odBoxOk 6
      ⟨775, 779, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_91 :
    b5bm_01bb_odBoxOk 6
      ⟨779, 783, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_92 :
    b5bm_01bb_odBoxOk 6
      ⟨783, 787, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_93 :
    b5bm_01bb_odBoxOk 6
      ⟨787, 791, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_94 :
    b5bm_01bb_odBoxOk 6
      ⟨791, 795, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_95 :
    b5bm_01bb_odBoxOk 6
      ⟨795, 799, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_96 :
    b5bm_01bb_odBoxOk 6
      ⟨799, 803, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_97 :
    b5bm_01bb_odBoxOk 6
      ⟨803, 807, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_98 :
    b5bm_01bb_odBoxOk 6
      ⟨807, 811, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_99 :
    b5bm_01bb_odBoxOk 6
      ⟨811, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_100 :
    b5bm_01bb_odBoxOk 6
      ⟨815, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_101 :
    b5bm_01bb_odBoxOk 6
      ⟨819, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_102 :
    b5bm_01bb_odBoxOk 6
      ⟨823, 827, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_103 :
    b5bm_01bb_odBoxOk 6
      ⟨827, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_104 :
    b5bm_01bb_odBoxOk 6
      ⟨831, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_105 :
    b5bm_01bb_odBoxOk 6
      ⟨835, 839, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_106 :
    b5bm_01bb_odBoxOk 6
      ⟨839, 843, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_107 :
    b5bm_01bb_odBoxOk 6
      ⟨843, 847, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_108 :
    b5bm_01bb_odBoxOk 6
      ⟨847, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_109 :
    b5bm_01bb_odBoxOk 6
      ⟨851, 859, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_110 :
    b5bm_01bb_odBoxOk 6
      ⟨859, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_111 :
    b5bm_01bb_odBoxOk 6
      ⟨867, 875, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_112 :
    b5bm_01bb_odBoxOk 6
      ⟨875, 883, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_113 :
    b5bm_01bb_odBoxOk 6
      ⟨883, 891, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_114 :
    b5bm_01bb_odBoxOk 6
      ⟨891, 899, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_115 :
    b5bm_01bb_odBoxOk 6
      ⟨899, 907, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_116 :
    b5bm_01bb_odBoxOk 6
      ⟨907, 915, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_117 :
    b5bm_01bb_odBoxOk 6
      ⟨915, 923, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_118 :
    b5bm_01bb_odBoxOk 6
      ⟨923, 931, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_119 :
    b5bm_01bb_odBoxOk 6
      ⟨931, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_120 :
    b5bm_01bb_odBoxOk 6
      ⟨939, 947, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_121 :
    b5bm_01bb_odBoxOk 6
      ⟨947, 955, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_122 :
    b5bm_01bb_odBoxOk 6
      ⟨955, 963, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_123 :
    b5bm_01bb_odBoxOk 6
      ⟨963, 979, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_124 :
    b5bm_01bb_odBoxOk 6
      ⟨979, 995, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_125 :
    b5bm_01bb_odBoxOk 6
      ⟨995, 1011, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_126 :
    b5bm_01bb_odBoxOk 6
      ⟨1011, 1027, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_127 :
    b5bm_01bb_odBoxOk 6
      ⟨1027, 1043, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_128 :
    b5bm_01bb_odBoxOk 6
      ⟨1043, 1059, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_129 :
    b5bm_01bb_odBoxOk 6
      ⟨1059, 1075, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_130 :
    b5bm_01bb_odBoxOk 6
      ⟨1075, 1091, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_131 :
    b5bm_01bb_odBoxOk 6
      ⟨1091, 1107, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_132 :
    b5bm_01bb_odBoxOk 6
      ⟨1107, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_133 :
    b5bm_01bb_odBoxOk 6
      ⟨1123, 1139, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_134 :
    b5bm_01bb_odBoxOk 6
      ⟨1139, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_135 :
    b5bm_01bb_odBoxOk 6
      ⟨1155, 1171, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_136 :
    b5bm_01bb_odBoxOk 6
      ⟨1171, 1187, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_137 :
    b5bm_01bb_odBoxOk 6
      ⟨1187, 1203, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_138 :
    b5bm_01bb_odBoxOk 6
      ⟨1203, 1235, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_139 :
    b5bm_01bb_odBoxOk 6
      ⟨1235, 1267, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_140 :
    b5bm_01bb_odBoxOk 6
      ⟨1267, 1299, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_141 :
    b5bm_01bb_odBoxOk 6
      ⟨1299, 1331, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_142 :
    b5bm_01bb_odBoxOk 6
      ⟨1331, 1363, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_143 :
    b5bm_01bb_odBoxOk 6
      ⟨1363, 1395, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_144 :
    b5bm_01bb_odBoxOk 6
      ⟨1395, 1427, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_145 :
    b5bm_01bb_odBoxOk 6
      ⟨1427, 1459, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_146 :
    b5bm_01bb_odBoxOk 6
      ⟨1459, 1491, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_147 :
    b5bm_01bb_odBoxOk 6
      ⟨1491, 1523, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_148 :
    b5bm_01bb_odBoxOk 6
      ⟨1523, 1555, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_149 :
    b5bm_01bb_odBoxOk 6
      ⟨1555, 1587, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_150 :
    b5bm_01bb_odBoxOk 6
      ⟨1587, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_151 :
    b5bm_01bb_odBoxOk 6
      ⟨1619, 1651, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_152 :
    b5bm_01bb_odBoxOk 6
      ⟨1651, 1683, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_153 :
    b5bm_01bb_odBoxOk 6
      ⟨1683, 1715, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_154 :
    b5bm_01bb_odBoxOk 6
      ⟨1715, 1747, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_155 :
    b5bm_01bb_odBoxOk 6
      ⟨1747, 1811, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_156 :
    b5bm_01bb_odBoxOk 6
      ⟨1811, 1875, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_157 :
    b5bm_01bb_odBoxOk 6
      ⟨1875, 1939, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_158 :
    b5bm_01bb_odBoxOk 6
      ⟨1939, 2003, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_159 :
    b5bm_01bb_odBoxOk 6
      ⟨2003, 2067, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_160 :
    b5bm_01bb_odBoxOk 6
      ⟨2067, 2131, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_161 :
    b5bm_01bb_odBoxOk 6
      ⟨2131, 2195, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_162 :
    b5bm_01bb_odBoxOk 6
      ⟨2195, 2259, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_163 :
    b5bm_01bb_odBoxOk 6
      ⟨2259, 2323, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_164 :
    b5bm_01bb_odBoxOk 6
      ⟨2323, 2387, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_165 :
    b5bm_01bb_odBoxOk 6
      ⟨2387, 2451, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_166 :
    b5bm_01bb_odBoxOk 6
      ⟨2451, 2515, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_167 :
    b5bm_01bb_odBoxOk 6
      ⟨2515, 2579, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_168 :
    b5bm_01bb_odBoxOk 6
      ⟨2579, 2643, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_169 :
    b5bm_01bb_odBoxOk 6
      ⟨2643, 2707, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_170 :
    b5bm_01bb_odBoxOk 6
      ⟨2707, 2771, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_171 :
    b5bm_01bb_odBoxOk 6
      ⟨2771, 2835, 64, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_172 :
    b5bm_01bb_odBoxOk 6
      ⟨2835, 2963, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_173 :
    b5bm_01bb_odBoxOk 6
      ⟨2963, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bm_01bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 6
      48 1
      623 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 6
      48 1
      7 1 (b5bm_01bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_59 <|
  hr
private theorem b5bm_01bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 6
      48 1
      939 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 6
      48 1
      623 64 (b5bm_01bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_119 <|
  hr
private theorem b5bm_01bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 6
      48 1
      939 64 b5bm_01bb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bm_01bb_od6_173 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bm_01bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bm_01bb_pPos b5bm_01bb_pNeg b5bm_01bb_pPosCol b5bm_01bb_pNegCol
      10361 10368 27755 27765 20000 6
      48 1
      7 1 b5bm_01bb_od6_boxes = true :=
  b5bm_01bb_od6_ok_s0 <|
  b5bm_01bb_od6_ok_s1 <|
  b5bm_01bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
