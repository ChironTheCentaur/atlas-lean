/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DM7HiR2T600aCore

/-!
# Mixed Odd Chunk 6 for `[0.51425,0.514625]x[1.372,1.37325]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7hr2t6_00a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7hr2t6_00a_od6_0 :
    m7hr2t6_00a_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_1 :
    m7hr2t6_00a_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_2 :
    m7hr2t6_00a_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_3 :
    m7hr2t6_00a_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_4 :
    m7hr2t6_00a_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_5 :
    m7hr2t6_00a_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_6 :
    m7hr2t6_00a_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_7 :
    m7hr2t6_00a_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_8 :
    m7hr2t6_00a_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_9 :
    m7hr2t6_00a_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_10 :
    m7hr2t6_00a_odBoxOk 6
      ⟨244, 245, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_11 :
    m7hr2t6_00a_odBoxOk 6
      ⟨490, 491, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_12 :
    m7hr2t6_00a_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_13 :
    m7hr2t6_00a_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_14 :
    m7hr2t6_00a_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_15 :
    m7hr2t6_00a_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_16 :
    m7hr2t6_00a_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_17 :
    m7hr2t6_00a_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_18 :
    m7hr2t6_00a_odBoxOk 6
      ⟨497, 499, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_19 :
    m7hr2t6_00a_odBoxOk 6
      ⟨499, 501, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_20 :
    m7hr2t6_00a_odBoxOk 6
      ⟨501, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_21 :
    m7hr2t6_00a_odBoxOk 6
      ⟨503, 505, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_22 :
    m7hr2t6_00a_odBoxOk 6
      ⟨505, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_23 :
    m7hr2t6_00a_odBoxOk 6
      ⟨507, 511, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_24 :
    m7hr2t6_00a_odBoxOk 6
      ⟨511, 515, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_25 :
    m7hr2t6_00a_odBoxOk 6
      ⟨515, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_26 :
    m7hr2t6_00a_odBoxOk 6
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_27 :
    m7hr2t6_00a_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_28 :
    m7hr2t6_00a_odBoxOk 6
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_29 :
    m7hr2t6_00a_odBoxOk 6
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_30 :
    m7hr2t6_00a_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_31 :
    m7hr2t6_00a_odBoxOk 6
      ⟨539, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_32 :
    m7hr2t6_00a_odBoxOk 6
      ⟨547, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_33 :
    m7hr2t6_00a_odBoxOk 6
      ⟨555, 563, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_34 :
    m7hr2t6_00a_odBoxOk 6
      ⟨563, 571, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_35 :
    m7hr2t6_00a_odBoxOk 6
      ⟨571, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_36 :
    m7hr2t6_00a_odBoxOk 6
      ⟨579, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_37 :
    m7hr2t6_00a_odBoxOk 6
      ⟨587, 595, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_38 :
    m7hr2t6_00a_odBoxOk 6
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_39 :
    m7hr2t6_00a_odBoxOk 6
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_40 :
    m7hr2t6_00a_odBoxOk 6
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_41 :
    m7hr2t6_00a_odBoxOk 6
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_42 :
    m7hr2t6_00a_odBoxOk 6
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_43 :
    m7hr2t6_00a_odBoxOk 6
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_44 :
    m7hr2t6_00a_odBoxOk 6
      ⟨643, 651, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_45 :
    m7hr2t6_00a_odBoxOk 6
      ⟨651, 659, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_46 :
    m7hr2t6_00a_odBoxOk 6
      ⟨659, 667, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_47 :
    m7hr2t6_00a_odBoxOk 6
      ⟨667, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_48 :
    m7hr2t6_00a_odBoxOk 6
      ⟨675, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_49 :
    m7hr2t6_00a_odBoxOk 6
      ⟨683, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_50 :
    m7hr2t6_00a_odBoxOk 6
      ⟨691, 699, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_51 :
    m7hr2t6_00a_odBoxOk 6
      ⟨699, 707, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_52 :
    m7hr2t6_00a_odBoxOk 6
      ⟨707, 711, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_53 :
    m7hr2t6_00a_odBoxOk 6
      ⟨711, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_54 :
    m7hr2t6_00a_odBoxOk 6
      ⟨715, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_55 :
    m7hr2t6_00a_odBoxOk 6
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_56 :
    m7hr2t6_00a_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_57 :
    m7hr2t6_00a_odBoxOk 6
      ⟨727, 731, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_58 :
    m7hr2t6_00a_odBoxOk 6
      ⟨731, 735, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_59 :
    m7hr2t6_00a_odBoxOk 6
      ⟨735, 739, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_60 :
    m7hr2t6_00a_odBoxOk 6
      ⟨739, 743, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_61 :
    m7hr2t6_00a_odBoxOk 6
      ⟨743, 747, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_62 :
    m7hr2t6_00a_odBoxOk 6
      ⟨747, 751, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_63 :
    m7hr2t6_00a_odBoxOk 6
      ⟨751, 755, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_64 :
    m7hr2t6_00a_odBoxOk 6
      ⟨755, 759, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_65 :
    m7hr2t6_00a_odBoxOk 6
      ⟨759, 763, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_66 :
    m7hr2t6_00a_odBoxOk 6
      ⟨763, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_67 :
    m7hr2t6_00a_odBoxOk 6
      ⟨767, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_68 :
    m7hr2t6_00a_odBoxOk 6
      ⟨771, 775, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_69 :
    m7hr2t6_00a_odBoxOk 6
      ⟨775, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_70 :
    m7hr2t6_00a_odBoxOk 6
      ⟨779, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_71 :
    m7hr2t6_00a_odBoxOk 6
      ⟨783, 791, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_72 :
    m7hr2t6_00a_odBoxOk 6
      ⟨791, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_73 :
    m7hr2t6_00a_odBoxOk 6
      ⟨799, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_74 :
    m7hr2t6_00a_odBoxOk 6
      ⟨807, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_75 :
    m7hr2t6_00a_odBoxOk 6
      ⟨815, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_76 :
    m7hr2t6_00a_odBoxOk 6
      ⟨823, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_77 :
    m7hr2t6_00a_odBoxOk 6
      ⟨831, 839, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_78 :
    m7hr2t6_00a_odBoxOk 6
      ⟨839, 847, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_79 :
    m7hr2t6_00a_odBoxOk 6
      ⟨847, 863, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_80 :
    m7hr2t6_00a_odBoxOk 6
      ⟨863, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_81 :
    m7hr2t6_00a_odBoxOk 6
      ⟨879, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_82 :
    m7hr2t6_00a_odBoxOk 6
      ⟨895, 911, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_83 :
    m7hr2t6_00a_odBoxOk 6
      ⟨911, 927, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_84 :
    m7hr2t6_00a_odBoxOk 6
      ⟨927, 943, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_85 :
    m7hr2t6_00a_odBoxOk 6
      ⟨943, 959, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_86 :
    m7hr2t6_00a_odBoxOk 6
      ⟨959, 975, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_87 :
    m7hr2t6_00a_odBoxOk 6
      ⟨975, 1007, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_88 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1007, 1039, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_89 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1039, 1071, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_90 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1071, 1103, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_91 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1103, 1135, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_92 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1135, 1167, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_93 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1167, 1199, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_94 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1199, 1231, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_95 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1231, 1295, 64, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_96 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1295, 1359, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_97 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1359, 1423, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_98 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1423, 1487, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_99 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1487, 1551, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_100 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1551, 1615, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_101 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1615, 1679, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_102 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1679, 1743, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_103 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1743, 1807, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_104 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1807, 1935, 64, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_105 :
    m7hr2t6_00a_odBoxOk 6
      ⟨1935, 2063, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_106 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2063, 2191, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_107 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2191, 2319, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_108 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2319, 2447, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_109 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2447, 2575, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_110 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2575, 2703, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_111 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2703, 2831, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_112 :
    m7hr2t6_00a_odBoxOk 6
      ⟨2831, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7hr2t6_00a_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 6
      48 1
      739 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 6
      48 1
      7 1 (m7hr2t6_00a_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_59 <|
  hr
private theorem m7hr2t6_00a_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 6
      48 1
      739 64 m7hr2t6_00a_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7hr2t6_00a_od6_112 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7hr2t6_00a_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7hr2t6_00a_pPos m7hr2t6_00a_pNeg m7hr2t6_00a_pPosCol m7hr2t6_00a_pNegCol
      4114 4117 10976 10986 8000 6
      48 1
      7 1 m7hr2t6_00a_od6_boxes = true :=
  m7hr2t6_00a_od6_ok_s0 <|
  m7hr2t6_00a_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
