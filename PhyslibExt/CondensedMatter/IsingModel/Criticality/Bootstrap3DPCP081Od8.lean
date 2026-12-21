/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP081Core

/-!
# Parent Odd Continuum Chunk 8 for `[1021/2000,64/125]x[527/400,531/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp081_od8_s0_0 :
    pcp081_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_1 :
    pcp081_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_2 :
    pcp081_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_3 :
    pcp081_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_4 :
    pcp081_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_5 :
    pcp081_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_6 :
    pcp081_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_7 :
    pcp081_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_8 :
    pcp081_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_9 :
    pcp081_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_10 :
    pcp081_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_11 :
    pcp081_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_12 :
    pcp081_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_13 :
    pcp081_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_14 :
    pcp081_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_15 :
    pcp081_odBoxOk 8
      ⟨321, 322, 32, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_16 :
    pcp081_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_17 :
    pcp081_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_18 :
    pcp081_odBoxOk 8
      ⟨646, 647, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_19 :
    pcp081_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_20 :
    pcp081_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_21 :
    pcp081_odBoxOk 8
      ⟨649, 650, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_22 :
    pcp081_odBoxOk 8
      ⟨650, 651, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_23 :
    pcp081_odBoxOk 8
      ⟨651, 652, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_24 :
    pcp081_odBoxOk 8
      ⟨652, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_25 :
    pcp081_odBoxOk 8
      ⟨653, 655, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_26 :
    pcp081_odBoxOk 8
      ⟨655, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_27 :
    pcp081_odBoxOk 8
      ⟨657, 659, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_28 :
    pcp081_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_29 :
    pcp081_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_30 :
    pcp081_odBoxOk 8
      ⟨663, 667, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_31 :
    pcp081_odBoxOk 8
      ⟨667, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_32 :
    pcp081_odBoxOk 8
      ⟨671, 675, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_33 :
    pcp081_odBoxOk 8
      ⟨675, 679, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_34 :
    pcp081_odBoxOk 8
      ⟨679, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_35 :
    pcp081_odBoxOk 8
      ⟨683, 687, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_36 :
    pcp081_odBoxOk 8
      ⟨687, 691, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_37 :
    pcp081_odBoxOk 8
      ⟨691, 699, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_38 :
    pcp081_odBoxOk 8
      ⟨699, 707, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_39 :
    pcp081_odBoxOk 8
      ⟨707, 715, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_40 :
    pcp081_odBoxOk 8
      ⟨715, 723, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_41 :
    pcp081_odBoxOk 8
      ⟨723, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_42 :
    pcp081_odBoxOk 8
      ⟨731, 739, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_43 :
    pcp081_odBoxOk 8
      ⟨739, 747, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_44 :
    pcp081_odBoxOk 8
      ⟨747, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_45 :
    pcp081_odBoxOk 8
      ⟨755, 763, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_46 :
    pcp081_odBoxOk 8
      ⟨763, 771, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_47 :
    pcp081_odBoxOk 8
      ⟨771, 779, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_48 :
    pcp081_odBoxOk 8
      ⟨779, 787, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_49 :
    pcp081_odBoxOk 8
      ⟨787, 803, 64, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_50 :
    pcp081_odBoxOk 8
      ⟨803, 819, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_51 :
    pcp081_odBoxOk 8
      ⟨819, 835, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_52 :
    pcp081_odBoxOk 8
      ⟨835, 851, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_53 :
    pcp081_odBoxOk 8
      ⟨851, 867, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_54 :
    pcp081_odBoxOk 8
      ⟨867, 883, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_55 :
    pcp081_odBoxOk 8
      ⟨883, 899, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_56 :
    pcp081_odBoxOk 8
      ⟨899, 915, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_57 :
    pcp081_odBoxOk 8
      ⟨915, 931, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_58 :
    pcp081_odBoxOk 8
      ⟨931, 947, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_59 :
    pcp081_odBoxOk 8
      ⟨947, 963, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_60 :
    pcp081_odBoxOk 8
      ⟨963, 979, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_61 :
    pcp081_odBoxOk 8
      ⟨979, 995, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_62 :
    pcp081_odBoxOk 8
      ⟨995, 1027, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_63 :
    pcp081_odBoxOk 8
      ⟨1027, 1059, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_64 :
    pcp081_odBoxOk 8
      ⟨1059, 1091, 64, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_65 :
    pcp081_odBoxOk 8
      ⟨1091, 1123, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_66 :
    pcp081_odBoxOk 8
      ⟨1123, 1155, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_67 :
    pcp081_odBoxOk 8
      ⟨1155, 1187, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_68 :
    pcp081_odBoxOk 8
      ⟨1187, 1219, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_69 :
    pcp081_odBoxOk 8
      ⟨1219, 1251, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_70 :
    pcp081_odBoxOk 8
      ⟨1251, 1283, 64, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_71 :
    pcp081_odBoxOk 8
      ⟨1283, 1347, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_72 :
    pcp081_odBoxOk 8
      ⟨1347, 1411, 64, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_73 :
    pcp081_odBoxOk 8
      ⟨1411, 1475, 64, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_74 :
    pcp081_odBoxOk 8
      ⟨1475, 1539, 64, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_75 :
    pcp081_odBoxOk 8
      ⟨1539, 1603, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_76 :
    pcp081_odBoxOk 8
      ⟨1603, 1667, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_77 :
    pcp081_odBoxOk 8
      ⟨1667, 1731, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_78 :
    pcp081_odBoxOk 8
      ⟨1731, 1795, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_79 :
    pcp081_odBoxOk 8
      ⟨1795, 1859, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_80 :
    pcp081_odBoxOk 8
      ⟨1859, 1987, 64, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_81 :
    pcp081_odBoxOk 8
      ⟨1987, 2115, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_82 :
    pcp081_odBoxOk 8
      ⟨2115, 2243, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_83 :
    pcp081_odBoxOk 8
      ⟨2243, 2371, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_84 :
    pcp081_odBoxOk 8
      ⟨2371, 2499, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_85 :
    pcp081_odBoxOk 8
      ⟨2499, 2627, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_86 :
    pcp081_odBoxOk 8
      ⟨2627, 2755, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_87 :
    pcp081_odBoxOk 8
      ⟨2755, 2883, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp081_od8_s0_88 :
    pcp081_odBoxOk 8
      ⟨2883, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp081_od8_s0_boxes_c0 : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 10, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨321, 322, 32, 38, 13, 1, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 12, 1, false⟩,
   ⟨646, 647, 64, 38, 12, 1, false⟩, ⟨647, 648, 64, 38, 12, 1, false⟩,
   ⟨648, 649, 64, 38, 13, 1, false⟩, ⟨649, 650, 64, 38, 12, 1, false⟩,
   ⟨650, 651, 64, 38, 12, 1, false⟩, ⟨651, 652, 64, 38, 11, 1, false⟩,
   ⟨652, 653, 64, 38, 11, 1, false⟩, ⟨653, 655, 64, 38, 12, 1, false⟩,
   ⟨655, 657, 64, 38, 11, 1, false⟩, ⟨657, 659, 64, 38, 10, 1, false⟩,
   ⟨659, 661, 64, 38, 10, 1, false⟩, ⟨661, 663, 64, 38, 9, 1, false⟩,
   ⟨663, 667, 64, 38, 11, 1, false⟩, ⟨667, 671, 64, 38, 9, 1, false⟩,
   ⟨671, 675, 64, 38, 9, 1, false⟩, ⟨675, 679, 64, 38, 8, 1, false⟩,
   ⟨679, 683, 64, 38, 8, 1, false⟩, ⟨683, 687, 64, 38, 8, 1, false⟩,
   ⟨687, 691, 64, 38, 8, 1, false⟩, ⟨691, 699, 64, 38, 10, 1, false⟩,
   ⟨699, 707, 64, 38, 8, 1, false⟩, ⟨707, 715, 64, 37, 8, 1, false⟩,
   ⟨715, 723, 64, 37, 7, 1, false⟩, ⟨723, 731, 64, 37, 7, 1, false⟩,
   ⟨731, 739, 64, 37, 7, 1, false⟩, ⟨739, 747, 64, 37, 7, 1, false⟩,
   ⟨747, 755, 64, 37, 7, 1, false⟩, ⟨755, 763, 64, 37, 7, 1, false⟩,
   ⟨763, 771, 64, 37, 6, 1, false⟩, ⟨771, 779, 64, 36, 6, 1, false⟩,
   ⟨779, 787, 64, 36, 6, 1, false⟩, ⟨787, 803, 64, 36, 9, 1, false⟩,
   ⟨803, 819, 64, 36, 7, 1, false⟩, ⟨819, 835, 64, 36, 7, 1, false⟩,
   ⟨835, 851, 64, 35, 7, 1, false⟩, ⟨851, 867, 64, 35, 7, 1, false⟩,
   ⟨867, 883, 64, 35, 6, 1, false⟩, ⟨883, 899, 64, 35, 6, 1, false⟩,
   ⟨899, 915, 64, 34, 6, 1, false⟩, ⟨915, 931, 64, 34, 6, 1, false⟩,
   ⟨931, 947, 64, 34, 5, 1, false⟩, ⟨947, 963, 64, 34, 5, 1, false⟩]
def pcp081_od8_s0_boxes_c1 : List OddFastBox :=
  [⟨963, 979, 64, 33, 5, 1, false⟩, ⟨979, 995, 64, 33, 5, 1, false⟩,
   ⟨995, 1027, 64, 33, 7, 1, false⟩, ⟨1027, 1059, 64, 32, 6, 1, false⟩,
   ⟨1059, 1091, 64, 32, 6, 1, false⟩, ⟨1091, 1123, 64, 31, 5, 1, false⟩,
   ⟨1123, 1155, 64, 31, 5, 1, false⟩, ⟨1155, 1187, 64, 30, 5, 1, false⟩,
   ⟨1187, 1219, 64, 30, 5, 1, false⟩, ⟨1219, 1251, 64, 29, 5, 1, false⟩,
   ⟨1251, 1283, 64, 29, 5, 1, false⟩, ⟨1283, 1347, 64, 28, 7, 1, false⟩,
   ⟨1347, 1411, 64, 27, 6, 1, false⟩, ⟨1411, 1475, 64, 26, 5, 1, false⟩,
   ⟨1475, 1539, 64, 25, 6, 0, false⟩, ⟨1539, 1603, 64, 24, 5, 0, false⟩,
   ⟨1603, 1667, 64, 23, 5, 0, false⟩, ⟨1667, 1731, 64, 22, 5, 0, false⟩,
   ⟨1731, 1795, 64, 21, 4, 0, false⟩, ⟨1795, 1859, 64, 20, 4, 0, false⟩,
   ⟨1859, 1987, 64, 19, 6, 1, false⟩, ⟨1987, 2115, 64, 17, 6, 0, false⟩,
   ⟨2115, 2243, 64, 15, 5, 0, false⟩, ⟨2243, 2371, 64, 13, 5, 0, false⟩,
   ⟨2371, 2499, 64, 11, 5, 0, false⟩, ⟨2499, 2627, 64, 9, 4, 0, false⟩,
   ⟨2627, 2755, 64, 7, 4, 0, false⟩, ⟨2755, 2883, 64, 5, 4, 0, false⟩,
   ⟨2883, 3072, 64, 3, 3, 0, false⟩]
def pcp081_od8_s0_boxes : List OddFastBox :=
  pcp081_od8_s0_boxes_c0 ++ pcp081_od8_s0_boxes_c1
private theorem pcp081_od8_s0_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 8 48 1 3072 64
      963 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 8 48 1 3072 64
      72 8 (pcp081_od8_s0_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_59 <|
  hr
private theorem pcp081_od8_s0_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 8 48 1 3072 64
      963 64 pcp081_od8_s0_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp081_od8_s0_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp081_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp081_pPos pcp081_pNeg pcp081_pPosCol pcp081_pNegCol
      1021 1024 2635 2655 2000 8 48 1 3072 64
      72 8 pcp081_od8_s0_boxes = true :=
  pcp081_od8_s0_ok_s0 <|
  pcp081_od8_s0_ok_last

theorem pcp081_od8_s0 :
    OnRect 1021 1024 2635 2655 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp081_alpha 48 1 8
        72 8 3072 64) :=
  pcp081_oddSeg 8 72 8 (by decide) 3072 64 (by decide)
    pcp081_od8_s0_boxes rfl pcp081_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
