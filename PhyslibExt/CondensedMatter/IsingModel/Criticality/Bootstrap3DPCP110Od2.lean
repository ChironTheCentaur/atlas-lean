/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP110Core

/-!
# Parent Odd Continuum Chunk 2 for `[10347/20000,324/625]x[2517/2000,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp110_od2_s0_0 :
    pcp110_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_1 :
    pcp110_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_2 :
    pcp110_odBoxOk 2
      ⟨50, 51, 16, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_3 :
    pcp110_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_4 :
    pcp110_odBoxOk 2
      ⟨103, 104, 32, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_5 :
    pcp110_odBoxOk 2
      ⟨208, 209, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_6 :
    pcp110_odBoxOk 2
      ⟨209, 210, 64, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_7 :
    pcp110_odBoxOk 2
      ⟨420, 421, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_8 :
    pcp110_odBoxOk 2
      ⟨421, 423, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_9 :
    pcp110_odBoxOk 2
      ⟨423, 425, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_10 :
    pcp110_odBoxOk 2
      ⟨425, 427, 128, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_11 :
    pcp110_odBoxOk 2
      ⟨427, 431, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_12 :
    pcp110_odBoxOk 2
      ⟨431, 435, 128, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_13 :
    pcp110_odBoxOk 2
      ⟨435, 439, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_14 :
    pcp110_odBoxOk 2
      ⟨439, 447, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_15 :
    pcp110_odBoxOk 2
      ⟨447, 455, 128, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_16 :
    pcp110_odBoxOk 2
      ⟨455, 459, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_17 :
    pcp110_odBoxOk 2
      ⟨459, 463, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_18 :
    pcp110_odBoxOk 2
      ⟨463, 471, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_19 :
    pcp110_odBoxOk 2
      ⟨471, 479, 128, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_20 :
    pcp110_odBoxOk 2
      ⟨479, 487, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_21 :
    pcp110_odBoxOk 2
      ⟨487, 495, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_22 :
    pcp110_odBoxOk 2
      ⟨495, 503, 128, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_23 :
    pcp110_odBoxOk 2
      ⟨503, 511, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_24 :
    pcp110_odBoxOk 2
      ⟨511, 519, 128, 45, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_25 :
    pcp110_odBoxOk 2
      ⟨519, 527, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_26 :
    pcp110_odBoxOk 2
      ⟨527, 535, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_27 :
    pcp110_odBoxOk 2
      ⟨535, 543, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_28 :
    pcp110_odBoxOk 2
      ⟨543, 551, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_29 :
    pcp110_odBoxOk 2
      ⟨551, 559, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_30 :
    pcp110_odBoxOk 2
      ⟨559, 567, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_31 :
    pcp110_odBoxOk 2
      ⟨567, 575, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_32 :
    pcp110_odBoxOk 2
      ⟨575, 583, 128, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_33 :
    pcp110_odBoxOk 2
      ⟨583, 591, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_34 :
    pcp110_odBoxOk 2
      ⟨591, 599, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_35 :
    pcp110_odBoxOk 2
      ⟨599, 607, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_36 :
    pcp110_odBoxOk 2
      ⟨607, 615, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_37 :
    pcp110_odBoxOk 2
      ⟨615, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_38 :
    pcp110_odBoxOk 2
      ⟨623, 631, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_39 :
    pcp110_odBoxOk 2
      ⟨631, 639, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_40 :
    pcp110_odBoxOk 2
      ⟨639, 643, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_41 :
    pcp110_odBoxOk 2
      ⟨643, 647, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_42 :
    pcp110_odBoxOk 2
      ⟨647, 651, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_43 :
    pcp110_odBoxOk 2
      ⟨651, 655, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_44 :
    pcp110_odBoxOk 2
      ⟨655, 659, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_45 :
    pcp110_odBoxOk 2
      ⟨659, 663, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_46 :
    pcp110_odBoxOk 2
      ⟨663, 667, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_47 :
    pcp110_odBoxOk 2
      ⟨667, 671, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_48 :
    pcp110_odBoxOk 2
      ⟨671, 675, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_49 :
    pcp110_odBoxOk 2
      ⟨675, 679, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_50 :
    pcp110_odBoxOk 2
      ⟨679, 683, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_51 :
    pcp110_odBoxOk 2
      ⟨683, 687, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_52 :
    pcp110_odBoxOk 2
      ⟨687, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_53 :
    pcp110_odBoxOk 2
      ⟨695, 703, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_54 :
    pcp110_odBoxOk 2
      ⟨703, 711, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_55 :
    pcp110_odBoxOk 2
      ⟨711, 719, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_56 :
    pcp110_odBoxOk 2
      ⟨719, 727, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_57 :
    pcp110_odBoxOk 2
      ⟨727, 735, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_58 :
    pcp110_odBoxOk 2
      ⟨735, 751, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_59 :
    pcp110_odBoxOk 2
      ⟨751, 767, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_60 :
    pcp110_odBoxOk 2
      ⟨767, 783, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_61 :
    pcp110_odBoxOk 2
      ⟨783, 799, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_62 :
    pcp110_odBoxOk 2
      ⟨799, 815, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_63 :
    pcp110_odBoxOk 2
      ⟨815, 831, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_64 :
    pcp110_odBoxOk 2
      ⟨831, 847, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_65 :
    pcp110_odBoxOk 2
      ⟨847, 863, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_66 :
    pcp110_odBoxOk 2
      ⟨863, 895, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_67 :
    pcp110_odBoxOk 2
      ⟨895, 927, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_68 :
    pcp110_odBoxOk 2
      ⟨927, 959, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_69 :
    pcp110_odBoxOk 2
      ⟨959, 991, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_70 :
    pcp110_odBoxOk 2
      ⟨991, 1023, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_71 :
    pcp110_odBoxOk 2
      ⟨1023, 1055, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_72 :
    pcp110_odBoxOk 2
      ⟨1055, 1087, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_73 :
    pcp110_odBoxOk 2
      ⟨1087, 1119, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_74 :
    pcp110_odBoxOk 2
      ⟨1119, 1151, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_75 :
    pcp110_odBoxOk 2
      ⟨1151, 1183, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_76 :
    pcp110_odBoxOk 2
      ⟨1183, 1247, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_77 :
    pcp110_odBoxOk 2
      ⟨1247, 1311, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_78 :
    pcp110_odBoxOk 2
      ⟨1311, 1375, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_79 :
    pcp110_odBoxOk 2
      ⟨1375, 1439, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_80 :
    pcp110_odBoxOk 2
      ⟨1439, 1503, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_81 :
    pcp110_odBoxOk 2
      ⟨1503, 1567, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_82 :
    pcp110_odBoxOk 2
      ⟨1567, 1631, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_83 :
    pcp110_odBoxOk 2
      ⟨1631, 1695, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_84 :
    pcp110_odBoxOk 2
      ⟨1695, 1759, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_85 :
    pcp110_odBoxOk 2
      ⟨1759, 1823, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_86 :
    pcp110_odBoxOk 2
      ⟨1823, 1887, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_87 :
    pcp110_odBoxOk 2
      ⟨1887, 2015, 128, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_88 :
    pcp110_odBoxOk 2
      ⟨2015, 2143, 128, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_89 :
    pcp110_odBoxOk 2
      ⟨2143, 2271, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_90 :
    pcp110_odBoxOk 2
      ⟨2271, 2399, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_91 :
    pcp110_odBoxOk 2
      ⟨2399, 2527, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_92 :
    pcp110_odBoxOk 2
      ⟨2527, 2655, 128, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_93 :
    pcp110_odBoxOk 2
      ⟨2655, 2783, 128, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_94 :
    pcp110_odBoxOk 2
      ⟨2783, 2911, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_95 :
    pcp110_odBoxOk 2
      ⟨2911, 3039, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_96 :
    pcp110_odBoxOk 2
      ⟨3039, 3295, 128, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_97 :
    pcp110_odBoxOk 2
      ⟨3295, 3551, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_98 :
    pcp110_odBoxOk 2
      ⟨3551, 3807, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_99 :
    pcp110_odBoxOk 2
      ⟨3807, 4063, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_100 :
    pcp110_odBoxOk 2
      ⟨4063, 4319, 128, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_101 :
    pcp110_odBoxOk 2
      ⟨4319, 4575, 128, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_102 :
    pcp110_odBoxOk 2
      ⟨4575, 4831, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_103 :
    pcp110_odBoxOk 2
      ⟨4831, 5087, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_104 :
    pcp110_odBoxOk 2
      ⟨5087, 5343, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_105 :
    pcp110_odBoxOk 2
      ⟨5343, 5855, 128, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp110_od2_s0_106 :
    pcp110_odBoxOk 2
      ⟨5855, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp110_od2_s0_boxes_c0 : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 14, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨103, 104, 32, 45, 17, 1, true⟩,
   ⟨208, 209, 64, 45, 14, 1, true⟩, ⟨209, 210, 64, 45, 17, 1, true⟩,
   ⟨420, 421, 128, 45, 15, 1, true⟩, ⟨421, 423, 128, 45, 17, 4, true⟩,
   ⟨423, 425, 128, 45, 16, 1, true⟩, ⟨425, 427, 128, 45, 14, 1, true⟩,
   ⟨427, 431, 128, 45, 16, 1, true⟩, ⟨431, 435, 128, 45, 13, 1, true⟩,
   ⟨435, 439, 128, 45, 12, 1, true⟩, ⟨439, 447, 128, 45, 13, 4, true⟩,
   ⟨447, 455, 128, 45, 12, 1, true⟩, ⟨455, 459, 128, 45, 10, 1, false⟩,
   ⟨459, 463, 128, 45, 10, 1, false⟩, ⟨463, 471, 128, 45, 12, 1, false⟩,
   ⟨471, 479, 128, 45, 11, 1, false⟩, ⟨479, 487, 128, 45, 10, 1, false⟩,
   ⟨487, 495, 128, 45, 10, 1, false⟩, ⟨495, 503, 128, 45, 10, 1, false⟩,
   ⟨503, 511, 128, 45, 9, 1, false⟩, ⟨511, 519, 128, 45, 9, 1, false⟩,
   ⟨519, 527, 128, 44, 9, 1, false⟩, ⟨527, 535, 128, 44, 9, 1, false⟩,
   ⟨535, 543, 128, 44, 9, 1, false⟩, ⟨543, 551, 128, 44, 9, 1, false⟩,
   ⟨551, 559, 128, 44, 9, 1, false⟩, ⟨559, 567, 128, 44, 9, 1, false⟩,
   ⟨567, 575, 128, 44, 9, 1, false⟩, ⟨575, 583, 128, 44, 9, 1, false⟩,
   ⟨583, 591, 128, 44, 10, 1, false⟩, ⟨591, 599, 128, 44, 10, 1, false⟩,
   ⟨599, 607, 128, 44, 10, 1, false⟩, ⟨607, 615, 128, 44, 10, 1, false⟩,
   ⟨615, 623, 128, 44, 11, 1, false⟩, ⟨623, 631, 128, 44, 11, 1, false⟩,
   ⟨631, 639, 128, 44, 12, 1, false⟩, ⟨639, 643, 128, 44, 11, 1, false⟩,
   ⟨643, 647, 128, 43, 11, 1, false⟩, ⟨647, 651, 128, 43, 11, 1, false⟩,
   ⟨651, 655, 128, 43, 11, 1, false⟩, ⟨655, 659, 128, 43, 12, 1, false⟩,
   ⟨659, 663, 128, 43, 12, 1, false⟩, ⟨663, 667, 128, 43, 12, 1, false⟩,
   ⟨667, 671, 128, 43, 12, 1, false⟩, ⟨671, 675, 128, 43, 11, 1, false⟩,
   ⟨675, 679, 128, 43, 11, 1, false⟩, ⟨679, 683, 128, 43, 11, 1, false⟩,
   ⟨683, 687, 128, 43, 11, 1, false⟩, ⟨687, 695, 128, 43, 12, 1, false⟩,
   ⟨695, 703, 128, 43, 11, 1, false⟩, ⟨703, 711, 128, 43, 10, 1, false⟩,
   ⟨711, 719, 128, 43, 9, 1, false⟩, ⟨719, 727, 128, 43, 9, 1, false⟩,
   ⟨727, 735, 128, 43, 9, 1, false⟩, ⟨735, 751, 128, 43, 10, 1, false⟩,
   ⟨751, 767, 128, 43, 9, 1, false⟩]
def pcp110_od2_s0_boxes_c1 : List OddFastBox :=
  [⟨767, 783, 128, 43, 9, 1, false⟩, ⟨783, 799, 128, 42, 8, 1, false⟩,
   ⟨799, 815, 128, 42, 8, 1, false⟩, ⟨815, 831, 128, 42, 7, 1, false⟩,
   ⟨831, 847, 128, 42, 7, 1, false⟩, ⟨847, 863, 128, 42, 7, 1, false⟩,
   ⟨863, 895, 128, 42, 9, 1, false⟩, ⟨895, 927, 128, 42, 8, 1, false⟩,
   ⟨927, 959, 128, 41, 7, 1, false⟩, ⟨959, 991, 128, 41, 7, 1, false⟩,
   ⟨991, 1023, 128, 41, 7, 1, false⟩, ⟨1023, 1055, 128, 41, 6, 1, false⟩,
   ⟨1055, 1087, 128, 40, 6, 1, false⟩, ⟨1087, 1119, 128, 40, 6, 1, false⟩,
   ⟨1119, 1151, 128, 40, 5, 1, false⟩, ⟨1151, 1183, 128, 40, 5, 1, false⟩,
   ⟨1183, 1247, 128, 39, 9, 1, false⟩, ⟨1247, 1311, 128, 39, 7, 1, false⟩,
   ⟨1311, 1375, 128, 38, 6, 1, false⟩, ⟨1375, 1439, 128, 38, 6, 1, false⟩,
   ⟨1439, 1503, 128, 37, 6, 0, false⟩, ⟨1503, 1567, 128, 37, 6, 0, false⟩,
   ⟨1567, 1631, 128, 36, 5, 0, false⟩, ⟨1631, 1695, 128, 36, 5, 0, false⟩,
   ⟨1695, 1759, 128, 35, 5, 0, false⟩, ⟨1759, 1823, 128, 35, 5, 0, false⟩,
   ⟨1823, 1887, 128, 34, 4, 0, false⟩, ⟨1887, 2015, 128, 34, 7, 1, false⟩,
   ⟨2015, 2143, 128, 33, 6, 0, false⟩, ⟨2143, 2271, 128, 32, 5, 0, false⟩,
   ⟨2271, 2399, 128, 31, 5, 0, false⟩, ⟨2399, 2527, 128, 30, 5, 0, false⟩,
   ⟨2527, 2655, 128, 29, 4, 0, false⟩, ⟨2655, 2783, 128, 28, 4, 0, false⟩,
   ⟨2783, 2911, 128, 27, 4, 0, false⟩, ⟨2911, 3039, 128, 26, 4, 0, false⟩,
   ⟨3039, 3295, 128, 25, 7, 0, false⟩, ⟨3295, 3551, 128, 23, 5, 0, false⟩,
   ⟨3551, 3807, 128, 21, 5, 0, false⟩, ⟨3807, 4063, 128, 19, 5, 0, false⟩,
   ⟨4063, 4319, 128, 17, 4, 0, false⟩, ⟨4319, 4575, 128, 15, 4, 0, false⟩,
   ⟨4575, 4831, 128, 13, 4, 0, false⟩, ⟨4831, 5087, 128, 11, 4, 0, false⟩,
   ⟨5087, 5343, 128, 9, 4, 0, false⟩, ⟨5343, 5855, 128, 7, 6, 0, false⟩,
   ⟨5855, 6144, 128, 3, 3, 0, false⟩]
def pcp110_od2_s0_boxes : List OddFastBox :=
  pcp110_od2_s0_boxes_c0 ++ pcp110_od2_s0_boxes_c1
private theorem pcp110_od2_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp110_pPos pcp110_pNeg pcp110_pPosCol pcp110_pNegCol
      10347 10368 25170 25200 20000 2 48 1 6144 128
      767 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp110_pPos pcp110_pNeg pcp110_pPosCol pcp110_pNegCol
      10347 10368 25170 25200 20000 2 48 1 6144 128
      48 16 (pcp110_od2_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_59 <|
  hr
private theorem pcp110_od2_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp110_pPos pcp110_pNeg pcp110_pPosCol pcp110_pNegCol
      10347 10368 25170 25200 20000 2 48 1 6144 128
      767 128 pcp110_od2_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp110_od2_s0_106 <|
  checkOddSegFast_nil (by decide)
theorem pcp110_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp110_pPos pcp110_pNeg pcp110_pPosCol pcp110_pNegCol
      10347 10368 25170 25200 20000 2 48 1 6144 128
      48 16 pcp110_od2_s0_boxes = true :=
  pcp110_od2_s0_ok_s0 <|
  pcp110_od2_s0_ok_last

theorem pcp110_od2_s0 :
    OnRect 10347 10368 25170 25200 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp110_alpha 48 1 2
        48 16 6144 128) :=
  pcp110_oddSeg 2 48 16 (by decide) 6144 128 (by decide)
    pcp110_od2_s0_boxes rfl pcp110_od2_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
