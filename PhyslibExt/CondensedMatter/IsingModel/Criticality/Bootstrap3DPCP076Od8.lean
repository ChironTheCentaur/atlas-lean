/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP076Core

/-!
# Parent Odd Continuum Chunk 8 for `[1021/2000,64/125]x[511/400,103/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp076_od8_s0_0 :
    pcp076_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_1 :
    pcp076_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_2 :
    pcp076_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_3 :
    pcp076_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_4 :
    pcp076_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_5 :
    pcp076_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_6 :
    pcp076_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_7 :
    pcp076_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_8 :
    pcp076_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_9 :
    pcp076_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_10 :
    pcp076_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_11 :
    pcp076_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_12 :
    pcp076_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_13 :
    pcp076_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_14 :
    pcp076_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_15 :
    pcp076_odBoxOk 8
      ⟨321, 322, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_16 :
    pcp076_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_17 :
    pcp076_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_18 :
    pcp076_odBoxOk 8
      ⟨646, 647, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_19 :
    pcp076_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_20 :
    pcp076_odBoxOk 8
      ⟨648, 649, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_21 :
    pcp076_odBoxOk 8
      ⟨649, 650, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_22 :
    pcp076_odBoxOk 8
      ⟨650, 651, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_23 :
    pcp076_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_24 :
    pcp076_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_25 :
    pcp076_odBoxOk 8
      ⟨653, 655, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_26 :
    pcp076_odBoxOk 8
      ⟨655, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_27 :
    pcp076_odBoxOk 8
      ⟨657, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_28 :
    pcp076_odBoxOk 8
      ⟨659, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_29 :
    pcp076_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_30 :
    pcp076_odBoxOk 8
      ⟨663, 667, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_31 :
    pcp076_odBoxOk 8
      ⟨667, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_32 :
    pcp076_odBoxOk 8
      ⟨671, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_33 :
    pcp076_odBoxOk 8
      ⟨675, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_34 :
    pcp076_odBoxOk 8
      ⟨679, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_35 :
    pcp076_odBoxOk 8
      ⟨683, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_36 :
    pcp076_odBoxOk 8
      ⟨687, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_37 :
    pcp076_odBoxOk 8
      ⟨691, 699, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_38 :
    pcp076_odBoxOk 8
      ⟨699, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_39 :
    pcp076_odBoxOk 8
      ⟨707, 715, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_40 :
    pcp076_odBoxOk 8
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_41 :
    pcp076_odBoxOk 8
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_42 :
    pcp076_odBoxOk 8
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_43 :
    pcp076_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_44 :
    pcp076_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_45 :
    pcp076_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_46 :
    pcp076_odBoxOk 8
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_47 :
    pcp076_odBoxOk 8
      ⟨771, 779, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_48 :
    pcp076_odBoxOk 8
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_49 :
    pcp076_odBoxOk 8
      ⟨787, 803, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_50 :
    pcp076_odBoxOk 8
      ⟨803, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_51 :
    pcp076_odBoxOk 8
      ⟨819, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_52 :
    pcp076_odBoxOk 8
      ⟨835, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_53 :
    pcp076_odBoxOk 8
      ⟨851, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_54 :
    pcp076_odBoxOk 8
      ⟨867, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_55 :
    pcp076_odBoxOk 8
      ⟨883, 899, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_56 :
    pcp076_odBoxOk 8
      ⟨899, 915, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_57 :
    pcp076_odBoxOk 8
      ⟨915, 931, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_58 :
    pcp076_odBoxOk 8
      ⟨931, 947, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_59 :
    pcp076_odBoxOk 8
      ⟨947, 963, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_60 :
    pcp076_odBoxOk 8
      ⟨963, 979, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_61 :
    pcp076_odBoxOk 8
      ⟨979, 1011, 64, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_62 :
    pcp076_odBoxOk 8
      ⟨1011, 1043, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_63 :
    pcp076_odBoxOk 8
      ⟨1043, 1075, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_64 :
    pcp076_odBoxOk 8
      ⟨1075, 1107, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_65 :
    pcp076_odBoxOk 8
      ⟨1107, 1139, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_66 :
    pcp076_odBoxOk 8
      ⟨1139, 1171, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_67 :
    pcp076_odBoxOk 8
      ⟨1171, 1203, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_68 :
    pcp076_odBoxOk 8
      ⟨1203, 1235, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_69 :
    pcp076_odBoxOk 8
      ⟨1235, 1267, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_70 :
    pcp076_odBoxOk 8
      ⟨1267, 1299, 64, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_71 :
    pcp076_odBoxOk 8
      ⟨1299, 1363, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_72 :
    pcp076_odBoxOk 8
      ⟨1363, 1427, 64, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_73 :
    pcp076_odBoxOk 8
      ⟨1427, 1491, 64, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_74 :
    pcp076_odBoxOk 8
      ⟨1491, 1555, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_75 :
    pcp076_odBoxOk 8
      ⟨1555, 1619, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_76 :
    pcp076_odBoxOk 8
      ⟨1619, 1683, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_77 :
    pcp076_odBoxOk 8
      ⟨1683, 1747, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_78 :
    pcp076_odBoxOk 8
      ⟨1747, 1811, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_79 :
    pcp076_odBoxOk 8
      ⟨1811, 1939, 64, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_80 :
    pcp076_odBoxOk 8
      ⟨1939, 2067, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_81 :
    pcp076_odBoxOk 8
      ⟨2067, 2195, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_82 :
    pcp076_odBoxOk 8
      ⟨2195, 2323, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_83 :
    pcp076_odBoxOk 8
      ⟨2323, 2451, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_84 :
    pcp076_odBoxOk 8
      ⟨2451, 2579, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_85 :
    pcp076_odBoxOk 8
      ⟨2579, 2707, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_86 :
    pcp076_odBoxOk 8
      ⟨2707, 2835, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp076_od8_s0_87 :
    pcp076_odBoxOk 8
      ⟨2835, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp076_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 10, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨321, 322, 32, 38, 12, 1, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 11, 1, false⟩,
   ⟨646, 647, 64, 38, 12, 1, false⟩, ⟨647, 648, 64, 38, 12, 1, false⟩,
   ⟨648, 649, 64, 38, 12, 1, false⟩, ⟨649, 650, 64, 38, 12, 1, false⟩,
   ⟨650, 651, 64, 38, 12, 1, false⟩, ⟨651, 652, 64, 38, 11, 1, false⟩,
   ⟨652, 653, 64, 38, 11, 1, false⟩, ⟨653, 655, 64, 38, 13, 1, false⟩,
   ⟨655, 657, 64, 38, 11, 1, false⟩, ⟨657, 659, 64, 38, 10, 1, false⟩,
   ⟨659, 661, 64, 38, 9, 1, false⟩, ⟨661, 663, 64, 38, 9, 1, false⟩,
   ⟨663, 667, 64, 38, 11, 1, false⟩, ⟨667, 671, 64, 38, 9, 1, false⟩,
   ⟨671, 675, 64, 38, 9, 1, false⟩, ⟨675, 679, 64, 38, 8, 1, false⟩,
   ⟨679, 683, 64, 38, 8, 1, false⟩, ⟨683, 687, 64, 38, 8, 1, false⟩,
   ⟨687, 691, 64, 38, 7, 1, false⟩, ⟨691, 699, 64, 38, 10, 1, false⟩,
   ⟨699, 707, 64, 38, 8, 1, false⟩, ⟨707, 715, 64, 37, 8, 1, false⟩,
   ⟨715, 723, 64, 37, 7, 1, false⟩, ⟨723, 731, 64, 37, 7, 1, false⟩,
   ⟨731, 739, 64, 37, 7, 1, false⟩, ⟨739, 747, 64, 37, 7, 1, false⟩,
   ⟨747, 755, 64, 37, 7, 1, false⟩, ⟨755, 763, 64, 37, 7, 1, false⟩,
   ⟨763, 771, 64, 37, 6, 1, false⟩, ⟨771, 779, 64, 36, 6, 1, false⟩,
   ⟨779, 787, 64, 36, 6, 1, false⟩, ⟨787, 803, 64, 36, 8, 1, false⟩,
   ⟨803, 819, 64, 36, 7, 1, false⟩, ⟨819, 835, 64, 36, 7, 1, false⟩,
   ⟨835, 851, 64, 35, 7, 1, false⟩, ⟨851, 867, 64, 35, 7, 1, false⟩,
   ⟨867, 883, 64, 35, 6, 1, false⟩, ⟨883, 899, 64, 35, 6, 1, false⟩,
   ⟨899, 915, 64, 34, 6, 1, false⟩, ⟨915, 931, 64, 34, 6, 1, false⟩,
   ⟨931, 947, 64, 34, 5, 1, false⟩, ⟨947, 963, 64, 34, 5, 1, false⟩]
def pcp076_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨963, 979, 64, 33, 5, 1, false⟩, ⟨979, 1011, 64, 33, 8, 1, false⟩,
   ⟨1011, 1043, 64, 33, 7, 1, false⟩, ⟨1043, 1075, 64, 32, 6, 1, false⟩,
   ⟨1075, 1107, 64, 32, 6, 1, false⟩, ⟨1107, 1139, 64, 31, 5, 1, false⟩,
   ⟨1139, 1171, 64, 31, 5, 1, false⟩, ⟨1171, 1203, 64, 30, 5, 1, false⟩,
   ⟨1203, 1235, 64, 30, 5, 1, false⟩, ⟨1235, 1267, 64, 29, 5, 1, false⟩,
   ⟨1267, 1299, 64, 29, 4, 1, false⟩, ⟨1299, 1363, 64, 28, 6, 1, false⟩,
   ⟨1363, 1427, 64, 27, 6, 1, false⟩, ⟨1427, 1491, 64, 26, 5, 1, false⟩,
   ⟨1491, 1555, 64, 25, 6, 0, false⟩, ⟨1555, 1619, 64, 24, 5, 0, false⟩,
   ⟨1619, 1683, 64, 23, 5, 0, false⟩, ⟨1683, 1747, 64, 22, 5, 0, false⟩,
   ⟨1747, 1811, 64, 21, 4, 0, false⟩, ⟨1811, 1939, 64, 20, 7, 1, false⟩,
   ⟨1939, 2067, 64, 18, 6, 0, false⟩, ⟨2067, 2195, 64, 16, 5, 0, false⟩,
   ⟨2195, 2323, 64, 14, 5, 0, false⟩, ⟨2323, 2451, 64, 12, 5, 0, false⟩,
   ⟨2451, 2579, 64, 10, 4, 0, false⟩, ⟨2579, 2707, 64, 8, 4, 0, false⟩,
   ⟨2707, 2835, 64, 6, 4, 0, false⟩, ⟨2835, 3072, 64, 4, 4, 0, false⟩]
def pcp076_od8_s0_boxes : List OddFastBox :=
  pcp076_od8_s0_boxes_c0 ++ pcp076_od8_s0_boxes_c1
private theorem pcp076_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 8 48 1 3072 64
      963 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 8 48 1 3072 64
      72 8 (pcp076_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_59 <|
  hr
private theorem pcp076_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 8 48 1 3072 64
      963 64 pcp076_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp076_od8_s0_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp076_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp076_pPos pcp076_pNeg pcp076_pPosCol pcp076_pNegCol
      1021 1024 2555 2575 2000 8 48 1 3072 64
      72 8 pcp076_od8_s0_boxes = true :=
  pcp076_od8_s0_ok_s0 <|
  pcp076_od8_s0_ok_last

theorem pcp076_od8_s0 :
    OnRect 1021 1024 2555 2575 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp076_alpha 48 1 8
        72 8 3072 64) :=
  pcp076_oddSeg 8 72 8 (by decide) 3072 64 (by decide)
    pcp076_od8_s0_boxes rfl pcp076_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
