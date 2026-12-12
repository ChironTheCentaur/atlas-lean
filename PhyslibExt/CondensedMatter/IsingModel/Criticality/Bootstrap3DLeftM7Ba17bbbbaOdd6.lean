/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba17bbbbaCore

/-!
# Mixed Odd Chunk 6 for `[0.514625,0.515]x[1.33375,1.334375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7ba_17bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_17bbbba_od6_0 :
    m7ba_17bbbba_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_1 :
    m7ba_17bbbba_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_2 :
    m7ba_17bbbba_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_3 :
    m7ba_17bbbba_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_4 :
    m7ba_17bbbba_odBoxOk 6
      ⟨232, 233, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_5 :
    m7ba_17bbbba_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_6 :
    m7ba_17bbbba_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_7 :
    m7ba_17bbbba_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_8 :
    m7ba_17bbbba_odBoxOk 6
      ⟨236, 237, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_9 :
    m7ba_17bbbba_odBoxOk 6
      ⟨474, 475, 64, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_10 :
    m7ba_17bbbba_odBoxOk 6
      ⟨475, 476, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_11 :
    m7ba_17bbbba_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_12 :
    m7ba_17bbbba_odBoxOk 6
      ⟨477, 478, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_13 :
    m7ba_17bbbba_odBoxOk 6
      ⟨478, 479, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_14 :
    m7ba_17bbbba_odBoxOk 6
      ⟨479, 480, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_15 :
    m7ba_17bbbba_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_16 :
    m7ba_17bbbba_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_17 :
    m7ba_17bbbba_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_18 :
    m7ba_17bbbba_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_19 :
    m7ba_17bbbba_odBoxOk 6
      ⟨484, 485, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_20 :
    m7ba_17bbbba_odBoxOk 6
      ⟨485, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_21 :
    m7ba_17bbbba_odBoxOk 6
      ⟨487, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_22 :
    m7ba_17bbbba_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_23 :
    m7ba_17bbbba_odBoxOk 6
      ⟨491, 493, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_24 :
    m7ba_17bbbba_odBoxOk 6
      ⟨493, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_25 :
    m7ba_17bbbba_odBoxOk 6
      ⟨495, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_26 :
    m7ba_17bbbba_odBoxOk 6
      ⟨499, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_27 :
    m7ba_17bbbba_odBoxOk 6
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_28 :
    m7ba_17bbbba_odBoxOk 6
      ⟨507, 511, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_29 :
    m7ba_17bbbba_odBoxOk 6
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_30 :
    m7ba_17bbbba_odBoxOk 6
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_31 :
    m7ba_17bbbba_odBoxOk 6
      ⟨519, 523, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_32 :
    m7ba_17bbbba_odBoxOk 6
      ⟨523, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_33 :
    m7ba_17bbbba_odBoxOk 6
      ⟨527, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_34 :
    m7ba_17bbbba_odBoxOk 6
      ⟨535, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_35 :
    m7ba_17bbbba_odBoxOk 6
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_36 :
    m7ba_17bbbba_odBoxOk 6
      ⟨551, 559, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_37 :
    m7ba_17bbbba_odBoxOk 6
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_38 :
    m7ba_17bbbba_odBoxOk 6
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_39 :
    m7ba_17bbbba_odBoxOk 6
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_40 :
    m7ba_17bbbba_odBoxOk 6
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_41 :
    m7ba_17bbbba_odBoxOk 6
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_42 :
    m7ba_17bbbba_odBoxOk 6
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_43 :
    m7ba_17bbbba_odBoxOk 6
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_44 :
    m7ba_17bbbba_odBoxOk 6
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_45 :
    m7ba_17bbbba_odBoxOk 6
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_46 :
    m7ba_17bbbba_odBoxOk 6
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_47 :
    m7ba_17bbbba_odBoxOk 6
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_48 :
    m7ba_17bbbba_odBoxOk 6
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_49 :
    m7ba_17bbbba_odBoxOk 6
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_50 :
    m7ba_17bbbba_odBoxOk 6
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_51 :
    m7ba_17bbbba_odBoxOk 6
      ⟨671, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_52 :
    m7ba_17bbbba_odBoxOk 6
      ⟨679, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_53 :
    m7ba_17bbbba_odBoxOk 6
      ⟨687, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_54 :
    m7ba_17bbbba_odBoxOk 6
      ⟨695, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_55 :
    m7ba_17bbbba_odBoxOk 6
      ⟨703, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_56 :
    m7ba_17bbbba_odBoxOk 6
      ⟨711, 719, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_57 :
    m7ba_17bbbba_odBoxOk 6
      ⟨719, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_58 :
    m7ba_17bbbba_odBoxOk 6
      ⟨727, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_59 :
    m7ba_17bbbba_odBoxOk 6
      ⟨735, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_60 :
    m7ba_17bbbba_odBoxOk 6
      ⟨743, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_61 :
    m7ba_17bbbba_odBoxOk 6
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_62 :
    m7ba_17bbbba_odBoxOk 6
      ⟨759, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_63 :
    m7ba_17bbbba_odBoxOk 6
      ⟨767, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_64 :
    m7ba_17bbbba_odBoxOk 6
      ⟨775, 783, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_65 :
    m7ba_17bbbba_odBoxOk 6
      ⟨783, 791, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_66 :
    m7ba_17bbbba_odBoxOk 6
      ⟨791, 799, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_67 :
    m7ba_17bbbba_odBoxOk 6
      ⟨799, 807, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_68 :
    m7ba_17bbbba_odBoxOk 6
      ⟨807, 815, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_69 :
    m7ba_17bbbba_odBoxOk 6
      ⟨815, 831, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_70 :
    m7ba_17bbbba_odBoxOk 6
      ⟨831, 847, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_71 :
    m7ba_17bbbba_odBoxOk 6
      ⟨847, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_72 :
    m7ba_17bbbba_odBoxOk 6
      ⟨863, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_73 :
    m7ba_17bbbba_odBoxOk 6
      ⟨879, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_74 :
    m7ba_17bbbba_odBoxOk 6
      ⟨895, 911, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_75 :
    m7ba_17bbbba_odBoxOk 6
      ⟨911, 927, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_76 :
    m7ba_17bbbba_odBoxOk 6
      ⟨927, 943, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_77 :
    m7ba_17bbbba_odBoxOk 6
      ⟨943, 959, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_78 :
    m7ba_17bbbba_odBoxOk 6
      ⟨959, 975, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_79 :
    m7ba_17bbbba_odBoxOk 6
      ⟨975, 991, 64, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_80 :
    m7ba_17bbbba_odBoxOk 6
      ⟨991, 1007, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_81 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1007, 1023, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_82 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1023, 1039, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_83 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1039, 1055, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_84 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1055, 1087, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_85 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1087, 1119, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_86 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1119, 1151, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_87 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1151, 1183, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_88 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1183, 1215, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_89 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1215, 1247, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_90 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1247, 1279, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_91 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1279, 1311, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_92 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1311, 1343, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_93 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1343, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_94 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1375, 1407, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_95 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1407, 1439, 64, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_96 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1439, 1503, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_97 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1503, 1567, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_98 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1567, 1631, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_99 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1631, 1695, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_100 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1695, 1759, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_101 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1759, 1823, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_102 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1823, 1887, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_103 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1887, 1951, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_104 :
    m7ba_17bbbba_odBoxOk 6
      ⟨1951, 2015, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_105 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2015, 2079, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_106 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2079, 2143, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_107 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2143, 2207, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_108 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2207, 2335, 64, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_109 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2335, 2463, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_110 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2463, 2591, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_111 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2591, 2719, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_112 :
    m7ba_17bbbba_odBoxOk 6
      ⟨2719, 2847, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_113 :
    m7ba_17bbbba_odBoxOk 6
      ⟨5694, 5919, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_114 :
    m7ba_17bbbba_odBoxOk 6
      ⟨5919, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_17bbbba_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 6
      48 1
      743 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 6
      48 1
      7 1 (m7ba_17bbbba_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_59 <|
  hr
private theorem m7ba_17bbbba_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 6
      48 1
      743 64 m7ba_17bbbba_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_17bbbba_od6_114 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7ba_17bbbba_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_17bbbba_pPos m7ba_17bbbba_pNeg m7ba_17bbbba_pPosCol m7ba_17bbbba_pNegCol
      4117 4120 10670 10675 8000 6
      48 1
      7 1 m7ba_17bbbba_od6_boxes = true :=
  m7ba_17bbbba_od6_ok_s0 <|
  m7ba_17bbbba_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
