/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP046Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[351/250,703/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp046_od8_s0_0 :
    pcp046_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_1 :
    pcp046_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_2 :
    pcp046_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_3 :
    pcp046_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_4 :
    pcp046_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_5 :
    pcp046_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_6 :
    pcp046_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_7 :
    pcp046_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_8 :
    pcp046_odBoxOk 8
      ⟨154, 155, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_9 :
    pcp046_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_10 :
    pcp046_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_11 :
    pcp046_odBoxOk 8
      ⟨312, 313, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_12 :
    pcp046_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_13 :
    pcp046_odBoxOk 8
      ⟨314, 315, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_14 :
    pcp046_odBoxOk 8
      ⟨630, 631, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_15 :
    pcp046_odBoxOk 8
      ⟨631, 632, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_16 :
    pcp046_odBoxOk 8
      ⟨632, 633, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_17 :
    pcp046_odBoxOk 8
      ⟨633, 634, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_18 :
    pcp046_odBoxOk 8
      ⟨634, 635, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_19 :
    pcp046_odBoxOk 8
      ⟨635, 636, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_20 :
    pcp046_odBoxOk 8
      ⟨636, 637, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_21 :
    pcp046_odBoxOk 8
      ⟨637, 638, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_22 :
    pcp046_odBoxOk 8
      ⟨638, 639, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_23 :
    pcp046_odBoxOk 8
      ⟨639, 640, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_24 :
    pcp046_odBoxOk 8
      ⟨640, 641, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_25 :
    pcp046_odBoxOk 8
      ⟨641, 643, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_26 :
    pcp046_odBoxOk 8
      ⟨643, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_27 :
    pcp046_odBoxOk 8
      ⟨645, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_28 :
    pcp046_odBoxOk 8
      ⟨647, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_29 :
    pcp046_odBoxOk 8
      ⟨649, 651, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_30 :
    pcp046_odBoxOk 8
      ⟨651, 655, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_31 :
    pcp046_odBoxOk 8
      ⟨655, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_32 :
    pcp046_odBoxOk 8
      ⟨659, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_33 :
    pcp046_odBoxOk 8
      ⟨663, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_34 :
    pcp046_odBoxOk 8
      ⟨667, 671, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_35 :
    pcp046_odBoxOk 8
      ⟨671, 675, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_36 :
    pcp046_odBoxOk 8
      ⟨675, 679, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_37 :
    pcp046_odBoxOk 8
      ⟨679, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_38 :
    pcp046_odBoxOk 8
      ⟨687, 695, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_39 :
    pcp046_odBoxOk 8
      ⟨695, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_40 :
    pcp046_odBoxOk 8
      ⟨703, 711, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_41 :
    pcp046_odBoxOk 8
      ⟨711, 719, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_42 :
    pcp046_odBoxOk 8
      ⟨719, 727, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_43 :
    pcp046_odBoxOk 8
      ⟨727, 735, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_44 :
    pcp046_odBoxOk 8
      ⟨735, 743, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_45 :
    pcp046_odBoxOk 8
      ⟨743, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_46 :
    pcp046_odBoxOk 8
      ⟨751, 759, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_47 :
    pcp046_odBoxOk 8
      ⟨759, 775, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_48 :
    pcp046_odBoxOk 8
      ⟨775, 791, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_49 :
    pcp046_odBoxOk 8
      ⟨791, 807, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_50 :
    pcp046_odBoxOk 8
      ⟨807, 823, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_51 :
    pcp046_odBoxOk 8
      ⟨823, 839, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_52 :
    pcp046_odBoxOk 8
      ⟨839, 855, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_53 :
    pcp046_odBoxOk 8
      ⟨855, 871, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_54 :
    pcp046_odBoxOk 8
      ⟨871, 887, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_55 :
    pcp046_odBoxOk 8
      ⟨887, 903, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_56 :
    pcp046_odBoxOk 8
      ⟨903, 919, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_57 :
    pcp046_odBoxOk 8
      ⟨919, 935, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_58 :
    pcp046_odBoxOk 8
      ⟨935, 967, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_59 :
    pcp046_odBoxOk 8
      ⟨967, 999, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_60 :
    pcp046_odBoxOk 8
      ⟨999, 1031, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_61 :
    pcp046_odBoxOk 8
      ⟨1031, 1063, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_62 :
    pcp046_odBoxOk 8
      ⟨1063, 1095, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_63 :
    pcp046_odBoxOk 8
      ⟨1095, 1127, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_64 :
    pcp046_odBoxOk 8
      ⟨1127, 1159, 64, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_65 :
    pcp046_odBoxOk 8
      ⟨1159, 1191, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_66 :
    pcp046_odBoxOk 8
      ⟨1191, 1223, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_67 :
    pcp046_odBoxOk 8
      ⟨1223, 1255, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_68 :
    pcp046_odBoxOk 8
      ⟨1255, 1287, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_69 :
    pcp046_odBoxOk 8
      ⟨1287, 1351, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_70 :
    pcp046_odBoxOk 8
      ⟨1351, 1415, 64, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_71 :
    pcp046_odBoxOk 8
      ⟨1415, 1479, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_72 :
    pcp046_odBoxOk 8
      ⟨1479, 1543, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_73 :
    pcp046_odBoxOk 8
      ⟨1543, 1607, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_74 :
    pcp046_odBoxOk 8
      ⟨1607, 1671, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_75 :
    pcp046_odBoxOk 8
      ⟨1671, 1735, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_76 :
    pcp046_odBoxOk 8
      ⟨1735, 1799, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_77 :
    pcp046_odBoxOk 8
      ⟨1799, 1863, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_78 :
    pcp046_odBoxOk 8
      ⟨1863, 1927, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_79 :
    pcp046_odBoxOk 8
      ⟨1927, 2055, 64, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_80 :
    pcp046_odBoxOk 8
      ⟨2055, 2183, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_81 :
    pcp046_odBoxOk 8
      ⟨2183, 2311, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_82 :
    pcp046_odBoxOk 8
      ⟨2311, 2439, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_83 :
    pcp046_odBoxOk 8
      ⟨2439, 2567, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_84 :
    pcp046_odBoxOk 8
      ⟨2567, 2695, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_85 :
    pcp046_odBoxOk 8
      ⟨2695, 2823, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_86 :
    pcp046_odBoxOk 8
      ⟨5646, 5895, 128, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od8_s0_87 :
    pcp046_odBoxOk 8
      ⟨5895, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp046_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 10, 1, true⟩, ⟨148, 149, 16, 39, 8, 1, true⟩,
   ⟨149, 150, 16, 39, 8, 1, true⟩, ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 8, 1, true⟩,
   ⟨152, 153, 16, 39, 9, 1, false⟩, ⟨153, 154, 16, 39, 10, 1, false⟩,
   ⟨154, 155, 16, 39, 12, 1, false⟩, ⟨310, 311, 32, 39, 9, 1, false⟩,
   ⟨311, 312, 32, 39, 9, 1, false⟩, ⟨312, 313, 32, 39, 10, 1, false⟩,
   ⟨313, 314, 32, 39, 10, 1, false⟩, ⟨314, 315, 32, 39, 11, 1, false⟩,
   ⟨630, 631, 64, 39, 10, 1, false⟩, ⟨631, 632, 64, 39, 10, 1, false⟩,
   ⟨632, 633, 64, 39, 11, 1, false⟩, ⟨633, 634, 64, 39, 11, 1, false⟩,
   ⟨634, 635, 64, 39, 12, 1, false⟩, ⟨635, 636, 64, 39, 12, 1, false⟩,
   ⟨636, 637, 64, 39, 12, 1, false⟩, ⟨637, 638, 64, 39, 12, 1, false⟩,
   ⟨638, 639, 64, 39, 11, 1, false⟩, ⟨639, 640, 64, 39, 11, 1, false⟩,
   ⟨640, 641, 64, 38, 10, 1, false⟩, ⟨641, 643, 64, 38, 12, 1, false⟩,
   ⟨643, 645, 64, 38, 10, 1, false⟩, ⟨645, 647, 64, 38, 10, 1, false⟩,
   ⟨647, 649, 64, 38, 9, 1, false⟩, ⟨649, 651, 64, 38, 9, 1, false⟩,
   ⟨651, 655, 64, 38, 11, 1, false⟩, ⟨655, 659, 64, 38, 9, 1, false⟩,
   ⟨659, 663, 64, 38, 9, 1, false⟩, ⟨663, 667, 64, 38, 8, 1, false⟩,
   ⟨667, 671, 64, 38, 8, 1, false⟩, ⟨671, 675, 64, 38, 7, 1, false⟩,
   ⟨675, 679, 64, 38, 7, 1, false⟩, ⟨679, 687, 64, 38, 9, 1, false⟩,
   ⟨687, 695, 64, 38, 8, 1, false⟩, ⟨695, 703, 64, 38, 7, 1, false⟩,
   ⟨703, 711, 64, 38, 7, 1, false⟩, ⟨711, 719, 64, 37, 7, 1, false⟩,
   ⟨719, 727, 64, 37, 7, 1, false⟩, ⟨727, 735, 64, 37, 7, 1, false⟩,
   ⟨735, 743, 64, 37, 6, 1, false⟩, ⟨743, 751, 64, 37, 6, 1, false⟩,
   ⟨751, 759, 64, 37, 6, 1, false⟩, ⟨759, 775, 64, 37, 8, 1, false⟩,
   ⟨775, 791, 64, 36, 7, 1, false⟩, ⟨791, 807, 64, 36, 7, 1, false⟩,
   ⟨807, 823, 64, 36, 7, 1, false⟩, ⟨823, 839, 64, 36, 6, 1, false⟩,
   ⟨839, 855, 64, 35, 6, 1, false⟩, ⟨855, 871, 64, 35, 5, 1, false⟩,
   ⟨871, 887, 64, 35, 5, 1, false⟩, ⟨887, 903, 64, 35, 5, 1, false⟩,
   ⟨903, 919, 64, 34, 5, 1, false⟩, ⟨919, 935, 64, 34, 5, 1, false⟩,
   ⟨935, 967, 64, 34, 8, 1, false⟩, ⟨967, 999, 64, 33, 7, 1, false⟩]
def pcp046_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨999, 1031, 64, 33, 6, 1, false⟩, ⟨1031, 1063, 64, 32, 5, 1, false⟩,
   ⟨1063, 1095, 64, 32, 5, 1, false⟩, ⟨1095, 1127, 64, 31, 5, 1, false⟩,
   ⟨1127, 1159, 64, 31, 7, 0, false⟩, ⟨1159, 1191, 64, 30, 6, 0, false⟩,
   ⟨1191, 1223, 64, 30, 5, 0, false⟩, ⟨1223, 1255, 64, 29, 5, 0, false⟩,
   ⟨1255, 1287, 64, 29, 5, 0, false⟩, ⟨1287, 1351, 64, 28, 7, 1, false⟩,
   ⟨1351, 1415, 64, 27, 8, 0, false⟩, ⟨1415, 1479, 64, 26, 6, 0, false⟩,
   ⟨1479, 1543, 64, 25, 5, 0, false⟩, ⟨1543, 1607, 64, 24, 5, 0, false⟩,
   ⟨1607, 1671, 64, 23, 5, 0, false⟩, ⟨1671, 1735, 64, 22, 5, 0, false⟩,
   ⟨1735, 1799, 64, 21, 4, 0, false⟩, ⟨1799, 1863, 64, 20, 4, 0, false⟩,
   ⟨1863, 1927, 64, 19, 4, 0, false⟩, ⟨1927, 2055, 64, 18, 7, 1, false⟩,
   ⟨2055, 2183, 64, 16, 6, 0, false⟩, ⟨2183, 2311, 64, 14, 5, 0, false⟩,
   ⟨2311, 2439, 64, 12, 5, 0, false⟩, ⟨2439, 2567, 64, 10, 5, 0, false⟩,
   ⟨2567, 2695, 64, 8, 4, 0, false⟩, ⟨2695, 2823, 64, 6, 4, 0, false⟩,
   ⟨5646, 5895, 128, 4, 3, 0, false⟩, ⟨5895, 6144, 128, 2, 2, 0, false⟩]
def pcp046_od8_s0_boxes : List OddFastBox :=
  pcp046_od8_s0_boxes_c0 ++ pcp046_od8_s0_boxes_c1
private theorem pcp046_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 8 48 1 6144 128
      999 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 8 48 1 6144 128
      72 8 (pcp046_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_59 <|
  hr
private theorem pcp046_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 8 48 1 6144 128
      999 64 pcp046_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od8_s0_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp046_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 8 48 1 6144 128
      72 8 pcp046_od8_s0_boxes = true :=
  pcp046_od8_s0_ok_s0 <|
  pcp046_od8_s0_ok_last

theorem pcp046_od8_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 8
        72 8 6144 128) :=
  pcp046_oddSeg 8 72 8 (by decide) 6144 128 (by decide)
    pcp046_od8_s0_boxes rfl pcp046_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
