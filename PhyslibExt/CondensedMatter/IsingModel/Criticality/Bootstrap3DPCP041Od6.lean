/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP041Core

/-!
# Parent Odd Continuum Chunk 6 for `[64/125,4111/8000]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp041_od6_s0_0 :
    pcp041_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_1 :
    pcp041_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_2 :
    pcp041_odBoxOk 6
      ⟨114, 115, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_3 :
    pcp041_odBoxOk 6
      ⟨115, 116, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_4 :
    pcp041_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_5 :
    pcp041_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_6 :
    pcp041_odBoxOk 6
      ⟨234, 235, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_7 :
    pcp041_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_8 :
    pcp041_odBoxOk 6
      ⟨236, 237, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_9 :
    pcp041_odBoxOk 6
      ⟨237, 238, 32, 41, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_10 :
    pcp041_odBoxOk 6
      ⟨476, 477, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_11 :
    pcp041_odBoxOk 6
      ⟨477, 478, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_12 :
    pcp041_odBoxOk 6
      ⟨478, 479, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_13 :
    pcp041_odBoxOk 6
      ⟨479, 480, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_14 :
    pcp041_odBoxOk 6
      ⟨480, 481, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_15 :
    pcp041_odBoxOk 6
      ⟨481, 482, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_16 :
    pcp041_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_17 :
    pcp041_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_18 :
    pcp041_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_19 :
    pcp041_odBoxOk 6
      ⟨485, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_20 :
    pcp041_odBoxOk 6
      ⟨487, 489, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_21 :
    pcp041_odBoxOk 6
      ⟨489, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_22 :
    pcp041_odBoxOk 6
      ⟨491, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_23 :
    pcp041_odBoxOk 6
      ⟨493, 495, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_24 :
    pcp041_odBoxOk 6
      ⟨495, 499, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_25 :
    pcp041_odBoxOk 6
      ⟨499, 503, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_26 :
    pcp041_odBoxOk 6
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_27 :
    pcp041_odBoxOk 6
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_28 :
    pcp041_odBoxOk 6
      ⟨511, 515, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_29 :
    pcp041_odBoxOk 6
      ⟨515, 519, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_30 :
    pcp041_odBoxOk 6
      ⟨519, 523, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_31 :
    pcp041_odBoxOk 6
      ⟨523, 527, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_32 :
    pcp041_odBoxOk 6
      ⟨527, 535, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_33 :
    pcp041_odBoxOk 6
      ⟨535, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_34 :
    pcp041_odBoxOk 6
      ⟨543, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_35 :
    pcp041_odBoxOk 6
      ⟨551, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_36 :
    pcp041_odBoxOk 6
      ⟨559, 567, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_37 :
    pcp041_odBoxOk 6
      ⟨567, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_38 :
    pcp041_odBoxOk 6
      ⟨575, 583, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_39 :
    pcp041_odBoxOk 6
      ⟨583, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_40 :
    pcp041_odBoxOk 6
      ⟨591, 599, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_41 :
    pcp041_odBoxOk 6
      ⟨599, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_42 :
    pcp041_odBoxOk 6
      ⟨607, 615, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_43 :
    pcp041_odBoxOk 6
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_44 :
    pcp041_odBoxOk 6
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_45 :
    pcp041_odBoxOk 6
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_46 :
    pcp041_odBoxOk 6
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_47 :
    pcp041_odBoxOk 6
      ⟨647, 655, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_48 :
    pcp041_odBoxOk 6
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_49 :
    pcp041_odBoxOk 6
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_50 :
    pcp041_odBoxOk 6
      ⟨671, 679, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_51 :
    pcp041_odBoxOk 6
      ⟨679, 687, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_52 :
    pcp041_odBoxOk 6
      ⟨687, 695, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_53 :
    pcp041_odBoxOk 6
      ⟨695, 703, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_54 :
    pcp041_odBoxOk 6
      ⟨703, 711, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_55 :
    pcp041_odBoxOk 6
      ⟨711, 719, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_56 :
    pcp041_odBoxOk 6
      ⟨719, 727, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_57 :
    pcp041_odBoxOk 6
      ⟨727, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_58 :
    pcp041_odBoxOk 6
      ⟨735, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_59 :
    pcp041_odBoxOk 6
      ⟨743, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_60 :
    pcp041_odBoxOk 6
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_61 :
    pcp041_odBoxOk 6
      ⟨759, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_62 :
    pcp041_odBoxOk 6
      ⟨767, 775, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_63 :
    pcp041_odBoxOk 6
      ⟨775, 783, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_64 :
    pcp041_odBoxOk 6
      ⟨783, 791, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_65 :
    pcp041_odBoxOk 6
      ⟨791, 799, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_66 :
    pcp041_odBoxOk 6
      ⟨799, 807, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_67 :
    pcp041_odBoxOk 6
      ⟨807, 815, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_68 :
    pcp041_odBoxOk 6
      ⟨815, 831, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_69 :
    pcp041_odBoxOk 6
      ⟨831, 847, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_70 :
    pcp041_odBoxOk 6
      ⟨847, 863, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_71 :
    pcp041_odBoxOk 6
      ⟨863, 879, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_72 :
    pcp041_odBoxOk 6
      ⟨879, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_73 :
    pcp041_odBoxOk 6
      ⟨895, 911, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_74 :
    pcp041_odBoxOk 6
      ⟨911, 927, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_75 :
    pcp041_odBoxOk 6
      ⟨927, 943, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_76 :
    pcp041_odBoxOk 6
      ⟨943, 959, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_77 :
    pcp041_odBoxOk 6
      ⟨959, 975, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_78 :
    pcp041_odBoxOk 6
      ⟨975, 991, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_79 :
    pcp041_odBoxOk 6
      ⟨991, 1007, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_80 :
    pcp041_odBoxOk 6
      ⟨1007, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_81 :
    pcp041_odBoxOk 6
      ⟨1023, 1039, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_82 :
    pcp041_odBoxOk 6
      ⟨1039, 1055, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_83 :
    pcp041_odBoxOk 6
      ⟨1055, 1087, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_84 :
    pcp041_odBoxOk 6
      ⟨1087, 1119, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_85 :
    pcp041_odBoxOk 6
      ⟨1119, 1151, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_86 :
    pcp041_odBoxOk 6
      ⟨1151, 1183, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_87 :
    pcp041_odBoxOk 6
      ⟨1183, 1215, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_88 :
    pcp041_odBoxOk 6
      ⟨1215, 1247, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_89 :
    pcp041_odBoxOk 6
      ⟨1247, 1279, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_90 :
    pcp041_odBoxOk 6
      ⟨1279, 1311, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_91 :
    pcp041_odBoxOk 6
      ⟨1311, 1343, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_92 :
    pcp041_odBoxOk 6
      ⟨1343, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_93 :
    pcp041_odBoxOk 6
      ⟨1375, 1407, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_94 :
    pcp041_odBoxOk 6
      ⟨1407, 1439, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_95 :
    pcp041_odBoxOk 6
      ⟨1439, 1503, 64, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_96 :
    pcp041_odBoxOk 6
      ⟨1503, 1567, 64, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_97 :
    pcp041_odBoxOk 6
      ⟨1567, 1631, 64, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_98 :
    pcp041_odBoxOk 6
      ⟨1631, 1695, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_99 :
    pcp041_odBoxOk 6
      ⟨1695, 1759, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_100 :
    pcp041_odBoxOk 6
      ⟨1759, 1823, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_101 :
    pcp041_odBoxOk 6
      ⟨1823, 1887, 64, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_102 :
    pcp041_odBoxOk 6
      ⟨1887, 1951, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_103 :
    pcp041_odBoxOk 6
      ⟨1951, 2015, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_104 :
    pcp041_odBoxOk 6
      ⟨2015, 2079, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_105 :
    pcp041_odBoxOk 6
      ⟨2079, 2143, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_106 :
    pcp041_odBoxOk 6
      ⟨2143, 2207, 64, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_107 :
    pcp041_odBoxOk 6
      ⟨2207, 2335, 64, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_108 :
    pcp041_odBoxOk 6
      ⟨2335, 2463, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_109 :
    pcp041_odBoxOk 6
      ⟨2463, 2591, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_110 :
    pcp041_odBoxOk 6
      ⟨2591, 2719, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_111 :
    pcp041_odBoxOk 6
      ⟨2719, 2847, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_112 :
    pcp041_odBoxOk 6
      ⟨5694, 5919, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp041_od6_s0_113 :
    pcp041_odBoxOk 6
      ⟨5919, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp041_od6_s0_boxes_c0 : List OddFastBox :=
  [⟨112, 113, 16, 41, 9, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 10, 1, true⟩, ⟨115, 116, 16, 41, 11, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 10, 1, true⟩, ⟨235, 236, 32, 41, 11, 1, true⟩,
   ⟨236, 237, 32, 41, 12, 1, true⟩, ⟨237, 238, 32, 41, 14, 4, true⟩,
   ⟨476, 477, 64, 41, 11, 1, true⟩, ⟨477, 478, 64, 41, 12, 1, true⟩,
   ⟨478, 479, 64, 41, 12, 1, true⟩, ⟨479, 480, 64, 41, 12, 1, true⟩,
   ⟨480, 481, 64, 41, 12, 1, false⟩, ⟨481, 482, 64, 41, 12, 1, false⟩,
   ⟨482, 483, 64, 41, 11, 1, false⟩, ⟨483, 484, 64, 41, 11, 1, false⟩,
   ⟨484, 485, 64, 41, 11, 1, false⟩, ⟨485, 487, 64, 41, 12, 1, false⟩,
   ⟨487, 489, 64, 41, 11, 1, false⟩, ⟨489, 491, 64, 41, 10, 1, false⟩,
   ⟨491, 493, 64, 41, 10, 1, false⟩, ⟨493, 495, 64, 41, 9, 1, false⟩,
   ⟨495, 499, 64, 41, 12, 1, false⟩, ⟨499, 503, 64, 41, 10, 1, false⟩,
   ⟨503, 507, 64, 41, 9, 1, false⟩, ⟨507, 511, 64, 41, 9, 1, false⟩,
   ⟨511, 515, 64, 41, 8, 1, false⟩, ⟨515, 519, 64, 40, 8, 1, false⟩,
   ⟨519, 523, 64, 40, 8, 1, false⟩, ⟨523, 527, 64, 40, 7, 1, false⟩,
   ⟨527, 535, 64, 40, 11, 1, false⟩, ⟨535, 543, 64, 40, 9, 1, false⟩,
   ⟨543, 551, 64, 40, 8, 1, false⟩, ⟨551, 559, 64, 40, 8, 1, false⟩,
   ⟨559, 567, 64, 40, 7, 1, false⟩, ⟨567, 575, 64, 40, 7, 1, false⟩,
   ⟨575, 583, 64, 40, 7, 1, false⟩, ⟨583, 591, 64, 39, 7, 1, false⟩,
   ⟨591, 599, 64, 39, 7, 1, false⟩, ⟨599, 607, 64, 39, 7, 1, false⟩,
   ⟨607, 615, 64, 39, 7, 1, false⟩, ⟨615, 623, 64, 39, 7, 1, false⟩,
   ⟨623, 631, 64, 39, 7, 1, false⟩, ⟨631, 639, 64, 39, 7, 1, false⟩,
   ⟨639, 647, 64, 39, 7, 1, false⟩, ⟨647, 655, 64, 38, 7, 1, false⟩,
   ⟨655, 663, 64, 38, 6, 1, false⟩, ⟨663, 671, 64, 38, 6, 1, false⟩,
   ⟨671, 679, 64, 38, 6, 1, false⟩, ⟨679, 687, 64, 38, 6, 1, false⟩,
   ⟨687, 695, 64, 38, 6, 1, false⟩, ⟨695, 703, 64, 38, 6, 1, false⟩,
   ⟨703, 711, 64, 38, 6, 1, false⟩, ⟨711, 719, 64, 37, 6, 1, false⟩,
   ⟨719, 727, 64, 37, 6, 1, false⟩, ⟨727, 735, 64, 37, 6, 1, false⟩,
   ⟨735, 743, 64, 37, 6, 1, false⟩, ⟨743, 751, 64, 37, 6, 1, false⟩]
def pcp041_od6_s0_boxes_c1 : List OddFastBox :=
  [⟨751, 759, 64, 37, 6, 1, false⟩, ⟨759, 767, 64, 37, 6, 1, false⟩,
   ⟨767, 775, 64, 37, 6, 1, false⟩, ⟨775, 783, 64, 36, 6, 1, false⟩,
   ⟨783, 791, 64, 36, 6, 1, false⟩, ⟨791, 799, 64, 36, 5, 1, false⟩,
   ⟨799, 807, 64, 36, 5, 1, false⟩, ⟨807, 815, 64, 36, 5, 1, false⟩,
   ⟨815, 831, 64, 36, 9, 1, false⟩, ⟨831, 847, 64, 36, 7, 1, false⟩,
   ⟨847, 863, 64, 35, 7, 1, false⟩, ⟨863, 879, 64, 35, 7, 1, false⟩,
   ⟨879, 895, 64, 35, 7, 1, false⟩, ⟨895, 911, 64, 35, 6, 1, false⟩,
   ⟨911, 927, 64, 34, 6, 1, false⟩, ⟨927, 943, 64, 34, 5, 1, false⟩,
   ⟨943, 959, 64, 34, 5, 1, false⟩, ⟨959, 975, 64, 34, 5, 1, false⟩,
   ⟨975, 991, 64, 33, 5, 1, false⟩, ⟨991, 1007, 64, 33, 5, 1, false⟩,
   ⟨1007, 1023, 64, 33, 5, 1, false⟩, ⟨1023, 1039, 64, 33, 5, 1, false⟩,
   ⟨1039, 1055, 64, 32, 5, 1, false⟩, ⟨1055, 1087, 64, 32, 7, 1, false⟩,
   ⟨1087, 1119, 64, 32, 6, 1, false⟩, ⟨1119, 1151, 64, 31, 6, 1, false⟩,
   ⟨1151, 1183, 64, 31, 5, 1, false⟩, ⟨1183, 1215, 64, 30, 5, 1, false⟩,
   ⟨1215, 1247, 64, 30, 5, 1, false⟩, ⟨1247, 1279, 64, 29, 5, 1, false⟩,
   ⟨1279, 1311, 64, 29, 5, 1, false⟩, ⟨1311, 1343, 64, 28, 7, 0, false⟩,
   ⟨1343, 1375, 64, 28, 5, 0, false⟩, ⟨1375, 1407, 64, 27, 5, 0, false⟩,
   ⟨1407, 1439, 64, 27, 5, 0, false⟩, ⟨1439, 1503, 64, 26, 7, 1, false⟩,
   ⟨1503, 1567, 64, 25, 6, 1, false⟩, ⟨1567, 1631, 64, 24, 6, 0, false⟩,
   ⟨1631, 1695, 64, 23, 5, 0, false⟩, ⟨1695, 1759, 64, 22, 5, 0, false⟩,
   ⟨1759, 1823, 64, 21, 5, 0, false⟩, ⟨1823, 1887, 64, 20, 5, 0, false⟩,
   ⟨1887, 1951, 64, 19, 5, 0, false⟩, ⟨1951, 2015, 64, 18, 4, 0, false⟩,
   ⟨2015, 2079, 64, 17, 4, 0, false⟩, ⟨2079, 2143, 64, 16, 4, 0, false⟩,
   ⟨2143, 2207, 64, 15, 4, 0, false⟩, ⟨2207, 2335, 64, 14, 6, 1, false⟩,
   ⟨2335, 2463, 64, 12, 6, 0, false⟩, ⟨2463, 2591, 64, 10, 5, 0, false⟩,
   ⟨2591, 2719, 64, 8, 5, 0, false⟩, ⟨2719, 2847, 64, 6, 5, 0, false⟩,
   ⟨5694, 5919, 128, 4, 3, 0, false⟩, ⟨5919, 6144, 128, 2, 2, 0, false⟩]
def pcp041_od6_s0_boxes : List OddFastBox :=
  pcp041_od6_s0_boxes_c0 ++ pcp041_od6_s0_boxes_c1
private theorem pcp041_od6_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 6 48 1 6144 128
      751 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 6 48 1 6144 128
      112 16 (pcp041_od6_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_59 <|
  hr
private theorem pcp041_od6_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 6 48 1 6144 128
      751 64 pcp041_od6_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp041_od6_s0_113 <|
  checkOddSegFast_nil (by decide)
theorem pcp041_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp041_pPos pcp041_pNeg pcp041_pPosCol pcp041_pNegCol
      4096 4111 10640 10680 8000 6 48 1 6144 128
      112 16 pcp041_od6_s0_boxes = true :=
  pcp041_od6_s0_ok_s0 <|
  pcp041_od6_s0_ok_last

theorem pcp041_od6_s0 :
    OnRect 4096 4111 10640 10680 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp041_alpha 48 1 6
        112 16 6144 128) :=
  pcp041_oddSeg 6 112 16 (by decide) 6144 128 (by decide)
    pcp041_od6_s0_boxes rfl pcp041_od6_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
