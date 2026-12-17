/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R4B08Core

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.3992,1.3994]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b6r4b_08` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r4b_08_od6_0 :
    b6r4b_08_odBoxOk 6
      ⟨56, 57, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_1 :
    b6r4b_08_odBoxOk 6
      ⟨57, 58, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_2 :
    b6r4b_08_odBoxOk 6
      ⟨58, 59, 8, 41, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_3 :
    b6r4b_08_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_4 :
    b6r4b_08_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_5 :
    b6r4b_08_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_6 :
    b6r4b_08_odBoxOk 6
      ⟨242, 243, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_7 :
    b6r4b_08_odBoxOk 6
      ⟨243, 244, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_8 :
    b6r4b_08_odBoxOk 6
      ⟨244, 245, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_9 :
    b6r4b_08_odBoxOk 6
      ⟨245, 246, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_10 :
    b6r4b_08_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_11 :
    b6r4b_08_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_12 :
    b6r4b_08_odBoxOk 6
      ⟨496, 497, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_13 :
    b6r4b_08_odBoxOk 6
      ⟨497, 498, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_14 :
    b6r4b_08_odBoxOk 6
      ⟨498, 499, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_15 :
    b6r4b_08_odBoxOk 6
      ⟨499, 500, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_16 :
    b6r4b_08_odBoxOk 6
      ⟨500, 501, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_17 :
    b6r4b_08_odBoxOk 6
      ⟨1002, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_18 :
    b6r4b_08_odBoxOk 6
      ⟨1003, 1004, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_19 :
    b6r4b_08_odBoxOk 6
      ⟨1004, 1005, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_20 :
    b6r4b_08_odBoxOk 6
      ⟨1005, 1006, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_21 :
    b6r4b_08_odBoxOk 6
      ⟨503, 504, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_22 :
    b6r4b_08_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_23 :
    b6r4b_08_odBoxOk 6
      ⟨505, 506, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_24 :
    b6r4b_08_odBoxOk 6
      ⟨506, 507, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_25 :
    b6r4b_08_odBoxOk 6
      ⟨507, 509, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_26 :
    b6r4b_08_odBoxOk 6
      ⟨509, 511, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_27 :
    b6r4b_08_odBoxOk 6
      ⟨511, 513, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_28 :
    b6r4b_08_odBoxOk 6
      ⟨513, 515, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_29 :
    b6r4b_08_odBoxOk 6
      ⟨515, 519, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_30 :
    b6r4b_08_odBoxOk 6
      ⟨519, 523, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_31 :
    b6r4b_08_odBoxOk 6
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_32 :
    b6r4b_08_odBoxOk 6
      ⟨527, 531, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_33 :
    b6r4b_08_odBoxOk 6
      ⟨531, 535, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_34 :
    b6r4b_08_odBoxOk 6
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_35 :
    b6r4b_08_odBoxOk 6
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_36 :
    b6r4b_08_odBoxOk 6
      ⟨543, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_37 :
    b6r4b_08_odBoxOk 6
      ⟨551, 559, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_38 :
    b6r4b_08_odBoxOk 6
      ⟨559, 567, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_39 :
    b6r4b_08_odBoxOk 6
      ⟨567, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_40 :
    b6r4b_08_odBoxOk 6
      ⟨575, 583, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_41 :
    b6r4b_08_odBoxOk 6
      ⟨583, 591, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_42 :
    b6r4b_08_odBoxOk 6
      ⟨591, 599, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_43 :
    b6r4b_08_odBoxOk 6
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_44 :
    b6r4b_08_odBoxOk 6
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_45 :
    b6r4b_08_odBoxOk 6
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_46 :
    b6r4b_08_odBoxOk 6
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_47 :
    b6r4b_08_odBoxOk 6
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_48 :
    b6r4b_08_odBoxOk 6
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_49 :
    b6r4b_08_odBoxOk 6
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_50 :
    b6r4b_08_odBoxOk 6
      ⟨655, 663, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_51 :
    b6r4b_08_odBoxOk 6
      ⟨663, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_52 :
    b6r4b_08_odBoxOk 6
      ⟨671, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_53 :
    b6r4b_08_odBoxOk 6
      ⟨679, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_54 :
    b6r4b_08_odBoxOk 6
      ⟨687, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_55 :
    b6r4b_08_odBoxOk 6
      ⟨695, 703, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_56 :
    b6r4b_08_odBoxOk 6
      ⟨703, 711, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_57 :
    b6r4b_08_odBoxOk 6
      ⟨711, 719, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_58 :
    b6r4b_08_odBoxOk 6
      ⟨719, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_59 :
    b6r4b_08_odBoxOk 6
      ⟨723, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_60 :
    b6r4b_08_odBoxOk 6
      ⟨727, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_61 :
    b6r4b_08_odBoxOk 6
      ⟨731, 735, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_62 :
    b6r4b_08_odBoxOk 6
      ⟨735, 739, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_63 :
    b6r4b_08_odBoxOk 6
      ⟨739, 743, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_64 :
    b6r4b_08_odBoxOk 6
      ⟨743, 747, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_65 :
    b6r4b_08_odBoxOk 6
      ⟨747, 751, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_66 :
    b6r4b_08_odBoxOk 6
      ⟨751, 755, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_67 :
    b6r4b_08_odBoxOk 6
      ⟨755, 759, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_68 :
    b6r4b_08_odBoxOk 6
      ⟨759, 763, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_69 :
    b6r4b_08_odBoxOk 6
      ⟨763, 767, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_70 :
    b6r4b_08_odBoxOk 6
      ⟨767, 771, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_71 :
    b6r4b_08_odBoxOk 6
      ⟨771, 775, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_72 :
    b6r4b_08_odBoxOk 6
      ⟨775, 779, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_73 :
    b6r4b_08_odBoxOk 6
      ⟨779, 783, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_74 :
    b6r4b_08_odBoxOk 6
      ⟨783, 791, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_75 :
    b6r4b_08_odBoxOk 6
      ⟨791, 799, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_76 :
    b6r4b_08_odBoxOk 6
      ⟨799, 807, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_77 :
    b6r4b_08_odBoxOk 6
      ⟨807, 815, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_78 :
    b6r4b_08_odBoxOk 6
      ⟨815, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_79 :
    b6r4b_08_odBoxOk 6
      ⟨823, 831, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_80 :
    b6r4b_08_odBoxOk 6
      ⟨831, 839, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_81 :
    b6r4b_08_odBoxOk 6
      ⟨839, 847, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_82 :
    b6r4b_08_odBoxOk 6
      ⟨847, 863, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_83 :
    b6r4b_08_odBoxOk 6
      ⟨863, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_84 :
    b6r4b_08_odBoxOk 6
      ⟨879, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_85 :
    b6r4b_08_odBoxOk 6
      ⟨895, 911, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_86 :
    b6r4b_08_odBoxOk 6
      ⟨911, 927, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_87 :
    b6r4b_08_odBoxOk 6
      ⟨927, 943, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_88 :
    b6r4b_08_odBoxOk 6
      ⟨943, 959, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_89 :
    b6r4b_08_odBoxOk 6
      ⟨959, 975, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_90 :
    b6r4b_08_odBoxOk 6
      ⟨975, 991, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_91 :
    b6r4b_08_odBoxOk 6
      ⟨991, 1023, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_92 :
    b6r4b_08_odBoxOk 6
      ⟨1023, 1055, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_93 :
    b6r4b_08_odBoxOk 6
      ⟨1055, 1087, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_94 :
    b6r4b_08_odBoxOk 6
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_95 :
    b6r4b_08_odBoxOk 6
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_96 :
    b6r4b_08_odBoxOk 6
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_97 :
    b6r4b_08_odBoxOk 6
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_98 :
    b6r4b_08_odBoxOk 6
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_99 :
    b6r4b_08_odBoxOk 6
      ⟨1247, 1279, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_100 :
    b6r4b_08_odBoxOk 6
      ⟨1279, 1311, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_101 :
    b6r4b_08_odBoxOk 6
      ⟨1311, 1375, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_102 :
    b6r4b_08_odBoxOk 6
      ⟨1375, 1439, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_103 :
    b6r4b_08_odBoxOk 6
      ⟨1439, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_104 :
    b6r4b_08_odBoxOk 6
      ⟨1503, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_105 :
    b6r4b_08_odBoxOk 6
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_106 :
    b6r4b_08_odBoxOk 6
      ⟨1631, 1695, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_107 :
    b6r4b_08_odBoxOk 6
      ⟨1695, 1759, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_108 :
    b6r4b_08_odBoxOk 6
      ⟨1759, 1823, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_109 :
    b6r4b_08_odBoxOk 6
      ⟨1823, 1887, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_110 :
    b6r4b_08_odBoxOk 6
      ⟨1887, 1951, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_111 :
    b6r4b_08_odBoxOk 6
      ⟨1951, 2015, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_112 :
    b6r4b_08_odBoxOk 6
      ⟨2015, 2143, 64, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_113 :
    b6r4b_08_odBoxOk 6
      ⟨2143, 2271, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_114 :
    b6r4b_08_odBoxOk 6
      ⟨2271, 2399, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_115 :
    b6r4b_08_odBoxOk 6
      ⟨2399, 2527, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_116 :
    b6r4b_08_odBoxOk 6
      ⟨2527, 2655, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_117 :
    b6r4b_08_odBoxOk 6
      ⟨2655, 2783, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_118 :
    b6r4b_08_odBoxOk 6
      ⟨2783, 2911, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_119 :
    b6r4b_08_odBoxOk 6
      ⟨2911, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b6r4b_08_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 6
      48 1
      727 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 6
      48 1
      7 1 (b6r4b_08_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_59 <|
  hr
private theorem b6r4b_08_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 6
      48 1
      727 64 b6r4b_08_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r4b_08_od6_119 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r4b_08_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r4b_08_pPos b6r4b_08_pNeg b6r4b_08_pPosCol b6r4b_08_pNegCol
      10361 10368 27984 27988 20000 6
      48 1
      7 1 b6r4b_08_od6_boxes = true :=
  b6r4b_08_od6_ok_s0 <|
  b6r4b_08_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
