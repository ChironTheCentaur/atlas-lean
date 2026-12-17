/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R102bbabaaCore

/-!
# Mixed Odd Chunk 6 for `[0.518312,0.518356]x[1.3965,1.396625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r1_02bbabaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r1_02bbabaa_od6_0 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_1 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_2 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_3 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_4 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_5 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_6 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_7 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_8 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_9 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_10 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_11 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_12 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_13 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_14 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_15 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_16 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_17 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_18 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_19 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_20 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨505, 506, 64, 41, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_21 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_22 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_23 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_24 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1015, 1016, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_25 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1016, 1017, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_26 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1017, 1018, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_27 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨509, 510, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_28 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨510, 511, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_29 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨511, 512, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_30 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨512, 513, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_31 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨513, 515, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_32 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨515, 517, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_33 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨517, 519, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_34 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨519, 521, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_35 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨521, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_36 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨523, 527, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_37 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨527, 531, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_38 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_39 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨535, 539, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_40 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨539, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_41 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_42 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_43 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_44 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨555, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_45 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨559, 563, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_46 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨563, 571, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_47 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨571, 579, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_48 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨579, 587, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_49 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_50 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨595, 603, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_51 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨603, 611, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_52 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨611, 619, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_53 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨619, 627, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_54 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_55 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_56 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_57 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_58 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨659, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_59 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨667, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_60 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨675, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_61 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨683, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_62 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨691, 699, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_63 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨699, 707, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_64 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨707, 715, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_65 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_66 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_67 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_68 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_69 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨731, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_70 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨735, 739, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_71 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨739, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_72 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨743, 747, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_73 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_74 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_75 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨755, 759, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_76 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨759, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_77 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨761, 763, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_78 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨763, 765, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_79 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨765, 767, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_80 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨767, 769, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_81 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨769, 771, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_82 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨771, 773, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_83 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨773, 775, 64, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_84 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨775, 777, 64, 36, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_85 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨777, 778, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_86 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨778, 779, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_87 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨779, 780, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_88 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨780, 781, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_89 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨781, 782, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_90 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨782, 783, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_91 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨783, 784, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_92 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨784, 785, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_93 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨785, 786, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_94 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨393, 394, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_95 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨394, 395, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_96 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨395, 396, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_97 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨396, 397, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_98 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨397, 398, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_99 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨398, 399, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_100 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨399, 400, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_101 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨200, 201, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_102 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨201, 202, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_103 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨202, 203, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_104 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨203, 204, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_105 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨204, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_106 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨205, 206, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_107 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨206, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_108 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨207, 208, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_109 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨208, 209, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_110 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨209, 211, 16, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_111 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨211, 213, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_112 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨213, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_113 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨215, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_114 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨217, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_115 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨219, 221, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_116 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨221, 223, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_117 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨223, 225, 16, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_118 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨225, 227, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_119 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨227, 229, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_120 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨229, 233, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_121 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨233, 237, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_122 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨237, 241, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_123 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨241, 245, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_124 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨245, 249, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_125 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_126 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨253, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_127 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨257, 261, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_128 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨261, 265, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_129 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨265, 269, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_130 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨269, 273, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_131 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨273, 277, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_132 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨277, 285, 16, 31, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_133 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨285, 293, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_134 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨293, 301, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_135 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_136 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_137 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_138 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_139 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_140 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_141 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_142 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_143 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨365, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_144 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨373, 381, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_145 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨381, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_146 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨389, 405, 16, 24, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_147 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨405, 421, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_148 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_149 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_150 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_151 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_152 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_153 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨501, 517, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_154 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨517, 533, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_155 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨533, 549, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_156 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨549, 565, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_157 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨565, 581, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_158 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨581, 597, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_159 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨597, 613, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_160 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨613, 629, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_161 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨629, 661, 16, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_162 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨661, 693, 16, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_163 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨693, 725, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_164 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1450, 1493, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_165 :
    b6r1_02bbabaa_odBoxOk 6
      ⟨1493, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r1_02bbabaa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6
      48 1
      675 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6
      48 1
      7 1 (b6r1_02bbabaa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_59 <|
  hr
private theorem b6r1_02bbabaa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6
      48 1
      229 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6
      48 1
      675 64 (b6r1_02bbabaa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_119 <|
  hr
private theorem b6r1_02bbabaa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6
      48 1
      229 16 b6r1_02bbabaa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r1_02bbabaa_od6_165 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r1_02bbabaa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r1_02bbabaa_pPos b6r1_02bbabaa_pNeg b6r1_02bbabaa_pPosCol b6r1_02bbabaa_pNegCol
      82930 82937 223440 223460 160000 6
      48 1
      7 1 b6r1_02bbabaa_od6_boxes = true :=
  b6r1_02bbabaa_od6_ok_s0 <|
  b6r1_02bbabaa_od6_ok_s1 <|
  b6r1_02bbabaa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
