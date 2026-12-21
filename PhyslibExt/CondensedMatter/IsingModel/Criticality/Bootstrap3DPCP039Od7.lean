/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP039Core

/-!
# Parent Odd Continuum Chunk 7 for `[1021/2000,64/125]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp039_od7_s0_0 :
    pcp039_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_1 :
    pcp039_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_2 :
    pcp039_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_3 :
    pcp039_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_4 :
    pcp039_odBoxOk 7
      ⟨264, 265, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_5 :
    pcp039_odBoxOk 7
      ⟨265, 266, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_6 :
    pcp039_odBoxOk 7
      ⟨532, 533, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_7 :
    pcp039_odBoxOk 7
      ⟨533, 534, 64, 40, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_8 :
    pcp039_odBoxOk 7
      ⟨1068, 1069, 128, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s0_9 :
    pcp039_odBoxOk 7
      ⟨1069, 1070, 128, 40, 15, 5, true⟩ = true := by
  decide +kernel
def pcp039_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩,
   ⟨131, 132, 16, 40, 11, 1, true⟩, ⟨264, 265, 32, 40, 10, 1, true⟩,
   ⟨265, 266, 32, 40, 11, 1, true⟩, ⟨532, 533, 64, 40, 11, 1, true⟩,
   ⟨533, 534, 64, 40, 12, 1, true⟩, ⟨1068, 1069, 128, 40, 13, 1, true⟩,
   ⟨1069, 1070, 128, 40, 15, 5, true⟩]
theorem pcp039_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 7 48 1 1070 128 128 16 pcp039_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od7_s0 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 7
        128 16 1070 128) :=
  pcp039_oddSeg 7 128 16 (by decide) 1070 128 (by decide)
    pcp039_od7_s0_boxes rfl pcp039_od7_s0_ok

theorem pcp039_od7_s1_0 :
    pcp039_odBoxOk 7
      ⟨543, 544, 64, 40, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_1 :
    pcp039_odBoxOk 7
      ⟨544, 545, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_2 :
    pcp039_odBoxOk 7
      ⟨545, 547, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_3 :
    pcp039_odBoxOk 7
      ⟨547, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_4 :
    pcp039_odBoxOk 7
      ⟨549, 551, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_5 :
    pcp039_odBoxOk 7
      ⟨551, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_6 :
    pcp039_odBoxOk 7
      ⟨553, 555, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_7 :
    pcp039_odBoxOk 7
      ⟨555, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_8 :
    pcp039_odBoxOk 7
      ⟨559, 563, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_9 :
    pcp039_odBoxOk 7
      ⟨563, 567, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_10 :
    pcp039_odBoxOk 7
      ⟨567, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_11 :
    pcp039_odBoxOk 7
      ⟨571, 575, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_12 :
    pcp039_odBoxOk 7
      ⟨575, 579, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_13 :
    pcp039_odBoxOk 7
      ⟨579, 583, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_14 :
    pcp039_odBoxOk 7
      ⟨583, 587, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_15 :
    pcp039_odBoxOk 7
      ⟨587, 591, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_16 :
    pcp039_odBoxOk 7
      ⟨591, 599, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_17 :
    pcp039_odBoxOk 7
      ⟨599, 607, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_18 :
    pcp039_odBoxOk 7
      ⟨607, 615, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_19 :
    pcp039_odBoxOk 7
      ⟨615, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_20 :
    pcp039_odBoxOk 7
      ⟨623, 631, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_21 :
    pcp039_odBoxOk 7
      ⟨631, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_22 :
    pcp039_odBoxOk 7
      ⟨639, 647, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_23 :
    pcp039_odBoxOk 7
      ⟨647, 655, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_24 :
    pcp039_odBoxOk 7
      ⟨655, 663, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_25 :
    pcp039_odBoxOk 7
      ⟨663, 671, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_26 :
    pcp039_odBoxOk 7
      ⟨671, 687, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_27 :
    pcp039_odBoxOk 7
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_28 :
    pcp039_odBoxOk 7
      ⟨703, 719, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_29 :
    pcp039_odBoxOk 7
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_30 :
    pcp039_odBoxOk 7
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_31 :
    pcp039_odBoxOk 7
      ⟨751, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_32 :
    pcp039_odBoxOk 7
      ⟨767, 783, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_33 :
    pcp039_odBoxOk 7
      ⟨783, 799, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_34 :
    pcp039_odBoxOk 7
      ⟨799, 815, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_35 :
    pcp039_odBoxOk 7
      ⟨815, 831, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_36 :
    pcp039_odBoxOk 7
      ⟨831, 863, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_37 :
    pcp039_odBoxOk 7
      ⟨863, 895, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_38 :
    pcp039_odBoxOk 7
      ⟨895, 927, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_39 :
    pcp039_odBoxOk 7
      ⟨927, 959, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_40 :
    pcp039_odBoxOk 7
      ⟨959, 991, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_41 :
    pcp039_odBoxOk 7
      ⟨991, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_42 :
    pcp039_odBoxOk 7
      ⟨1023, 1055, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_43 :
    pcp039_odBoxOk 7
      ⟨1055, 1087, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_44 :
    pcp039_odBoxOk 7
      ⟨1087, 1119, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_45 :
    pcp039_odBoxOk 7
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_46 :
    pcp039_odBoxOk 7
      ⟨1151, 1215, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_47 :
    pcp039_odBoxOk 7
      ⟨1215, 1279, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_48 :
    pcp039_odBoxOk 7
      ⟨1279, 1343, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_49 :
    pcp039_odBoxOk 7
      ⟨1343, 1407, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_50 :
    pcp039_odBoxOk 7
      ⟨1407, 1471, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_51 :
    pcp039_odBoxOk 7
      ⟨1471, 1535, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_52 :
    pcp039_odBoxOk 7
      ⟨1535, 1599, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_53 :
    pcp039_odBoxOk 7
      ⟨1599, 1663, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_54 :
    pcp039_odBoxOk 7
      ⟨1663, 1727, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_55 :
    pcp039_odBoxOk 7
      ⟨1727, 1791, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_56 :
    pcp039_odBoxOk 7
      ⟨1791, 1855, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_57 :
    pcp039_odBoxOk 7
      ⟨1855, 1983, 64, 20, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_58 :
    pcp039_odBoxOk 7
      ⟨1983, 2111, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_59 :
    pcp039_odBoxOk 7
      ⟨2111, 2239, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_60 :
    pcp039_odBoxOk 7
      ⟨2239, 2367, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_61 :
    pcp039_odBoxOk 7
      ⟨2367, 2495, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_62 :
    pcp039_odBoxOk 7
      ⟨2495, 2623, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_63 :
    pcp039_odBoxOk 7
      ⟨2623, 2751, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_64 :
    pcp039_odBoxOk 7
      ⟨2751, 2879, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp039_od7_s1_65 :
    pcp039_odBoxOk 7
      ⟨2879, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp039_od7_s1_boxes : List OddFastBox :=
  [⟨543, 544, 64, 40, 13, 1, true⟩, ⟨544, 545, 64, 40, 11, 1, false⟩,
   ⟨545, 547, 64, 40, 14, 1, false⟩, ⟨547, 549, 64, 40, 11, 1, false⟩,
   ⟨549, 551, 64, 40, 10, 1, false⟩, ⟨551, 553, 64, 40, 9, 1, false⟩,
   ⟨553, 555, 64, 40, 9, 1, false⟩, ⟨555, 559, 64, 40, 11, 1, false⟩,
   ⟨559, 563, 64, 40, 9, 1, false⟩, ⟨563, 567, 64, 40, 9, 1, false⟩,
   ⟨567, 571, 64, 40, 9, 1, false⟩, ⟨571, 575, 64, 40, 8, 1, false⟩,
   ⟨575, 579, 64, 40, 8, 1, false⟩, ⟨579, 583, 64, 39, 8, 1, false⟩,
   ⟨583, 587, 64, 39, 7, 1, false⟩, ⟨587, 591, 64, 39, 7, 1, false⟩,
   ⟨591, 599, 64, 39, 9, 1, false⟩, ⟨599, 607, 64, 39, 8, 1, false⟩,
   ⟨607, 615, 64, 39, 8, 1, false⟩, ⟨615, 623, 64, 39, 7, 1, false⟩,
   ⟨623, 631, 64, 39, 7, 1, false⟩, ⟨631, 639, 64, 39, 7, 1, false⟩,
   ⟨639, 647, 64, 39, 7, 1, false⟩, ⟨647, 655, 64, 38, 6, 1, false⟩,
   ⟨655, 663, 64, 38, 6, 1, false⟩, ⟨663, 671, 64, 38, 6, 1, false⟩,
   ⟨671, 687, 64, 38, 9, 1, false⟩, ⟨687, 703, 64, 38, 7, 1, false⟩,
   ⟨703, 719, 64, 38, 7, 1, false⟩, ⟨719, 735, 64, 37, 6, 1, false⟩,
   ⟨735, 751, 64, 37, 6, 1, false⟩, ⟨751, 767, 64, 37, 6, 1, false⟩,
   ⟨767, 783, 64, 37, 5, 1, false⟩, ⟨783, 799, 64, 36, 5, 1, false⟩,
   ⟨799, 815, 64, 36, 5, 1, false⟩, ⟨815, 831, 64, 36, 5, 1, false⟩,
   ⟨831, 863, 64, 36, 7, 1, false⟩, ⟨863, 895, 64, 35, 6, 1, false⟩,
   ⟨895, 927, 64, 35, 6, 1, false⟩, ⟨927, 959, 64, 34, 5, 1, false⟩,
   ⟨959, 991, 64, 34, 5, 1, false⟩, ⟨991, 1023, 64, 33, 5, 1, false⟩,
   ⟨1023, 1055, 64, 33, 5, 1, false⟩, ⟨1055, 1087, 64, 32, 5, 1, false⟩,
   ⟨1087, 1119, 64, 32, 7, 0, false⟩, ⟨1119, 1151, 64, 31, 5, 0, false⟩,
   ⟨1151, 1215, 64, 31, 7, 1, false⟩, ⟨1215, 1279, 64, 30, 6, 1, false⟩,
   ⟨1279, 1343, 64, 29, 7, 0, false⟩, ⟨1343, 1407, 64, 28, 5, 0, false⟩,
   ⟨1407, 1471, 64, 27, 5, 0, false⟩, ⟨1471, 1535, 64, 26, 5, 0, false⟩,
   ⟨1535, 1599, 64, 25, 4, 0, false⟩, ⟨1599, 1663, 64, 24, 4, 0, false⟩,
   ⟨1663, 1727, 64, 23, 4, 0, false⟩, ⟨1727, 1791, 64, 22, 4, 0, false⟩,
   ⟨1791, 1855, 64, 21, 4, 0, false⟩, ⟨1855, 1983, 64, 20, 9, 0, false⟩,
   ⟨1983, 2111, 64, 18, 6, 0, false⟩, ⟨2111, 2239, 64, 16, 5, 0, false⟩,
   ⟨2239, 2367, 64, 14, 5, 0, false⟩, ⟨2367, 2495, 64, 12, 5, 0, false⟩,
   ⟨2495, 2623, 64, 10, 4, 0, false⟩, ⟨2623, 2751, 64, 8, 4, 0, false⟩,
   ⟨2751, 2879, 64, 6, 4, 0, false⟩, ⟨2879, 3072, 64, 4, 4, 0, false⟩]
theorem pcp039_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp039_pPos pcp039_pNeg pcp039_pPosCol pcp039_pNegCol
      1021 1024 2480 2500 2000 7 48 1 3072 64 543 64 pcp039_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp039_od7_s1_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp039_od7_s1 :
    OnRect 1021 1024 2480 2500 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp039_alpha 48 1 7
        543 64 3072 64) :=
  pcp039_oddSeg 7 543 64 (by decide) 3072 64 (by decide)
    pcp039_od7_s1_boxes rfl pcp039_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
