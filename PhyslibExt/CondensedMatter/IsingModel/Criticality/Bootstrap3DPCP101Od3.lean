/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od3_s0_0 :
    pcp101_odBoxOk 3
      ⟨344, 345, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_1 :
    pcp101_odBoxOk 3
      ⟨345, 347, 64, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_2 :
    pcp101_odBoxOk 3
      ⟨347, 349, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_3 :
    pcp101_odBoxOk 3
      ⟨349, 351, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_4 :
    pcp101_odBoxOk 3
      ⟨351, 355, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_5 :
    pcp101_odBoxOk 3
      ⟨355, 359, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_6 :
    pcp101_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_7 :
    pcp101_odBoxOk 3
      ⟨363, 367, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_8 :
    pcp101_odBoxOk 3
      ⟨367, 371, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_9 :
    pcp101_odBoxOk 3
      ⟨371, 375, 64, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_10 :
    pcp101_odBoxOk 3
      ⟨375, 379, 64, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_11 :
    pcp101_odBoxOk 3
      ⟨379, 387, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_12 :
    pcp101_odBoxOk 3
      ⟨387, 395, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_13 :
    pcp101_odBoxOk 3
      ⟨395, 403, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_14 :
    pcp101_odBoxOk 3
      ⟨403, 411, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_15 :
    pcp101_odBoxOk 3
      ⟨411, 419, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_16 :
    pcp101_odBoxOk 3
      ⟨419, 427, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_17 :
    pcp101_odBoxOk 3
      ⟨427, 435, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_18 :
    pcp101_odBoxOk 3
      ⟨435, 443, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_19 :
    pcp101_odBoxOk 3
      ⟨443, 451, 64, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_20 :
    pcp101_odBoxOk 3
      ⟨451, 459, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_21 :
    pcp101_odBoxOk 3
      ⟨459, 475, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_22 :
    pcp101_odBoxOk 3
      ⟨475, 491, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_23 :
    pcp101_odBoxOk 3
      ⟨491, 507, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_24 :
    pcp101_odBoxOk 3
      ⟨507, 523, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_25 :
    pcp101_odBoxOk 3
      ⟨523, 539, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_26 :
    pcp101_odBoxOk 3
      ⟨539, 555, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_27 :
    pcp101_odBoxOk 3
      ⟨555, 571, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_28 :
    pcp101_odBoxOk 3
      ⟨571, 587, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_29 :
    pcp101_odBoxOk 3
      ⟨587, 603, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_30 :
    pcp101_odBoxOk 3
      ⟨603, 619, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_31 :
    pcp101_odBoxOk 3
      ⟨619, 635, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_32 :
    pcp101_odBoxOk 3
      ⟨635, 651, 64, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_33 :
    pcp101_odBoxOk 3
      ⟨651, 667, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_34 :
    pcp101_odBoxOk 3
      ⟨667, 683, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_35 :
    pcp101_odBoxOk 3
      ⟨683, 699, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_36 :
    pcp101_odBoxOk 3
      ⟨699, 715, 64, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_37 :
    pcp101_odBoxOk 3
      ⟨715, 747, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_38 :
    pcp101_odBoxOk 3
      ⟨747, 779, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_39 :
    pcp101_odBoxOk 3
      ⟨779, 811, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_40 :
    pcp101_odBoxOk 3
      ⟨811, 843, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_41 :
    pcp101_odBoxOk 3
      ⟨843, 875, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_42 :
    pcp101_odBoxOk 3
      ⟨875, 907, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_43 :
    pcp101_odBoxOk 3
      ⟨907, 939, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_44 :
    pcp101_odBoxOk 3
      ⟨939, 971, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_45 :
    pcp101_odBoxOk 3
      ⟨971, 1003, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_46 :
    pcp101_odBoxOk 3
      ⟨1003, 1035, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_47 :
    pcp101_odBoxOk 3
      ⟨1035, 1067, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_48 :
    pcp101_odBoxOk 3
      ⟨1067, 1099, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_49 :
    pcp101_odBoxOk 3
      ⟨1099, 1131, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_50 :
    pcp101_odBoxOk 3
      ⟨1131, 1163, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_51 :
    pcp101_odBoxOk 3
      ⟨1163, 1195, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_52 :
    pcp101_odBoxOk 3
      ⟨1195, 1227, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_53 :
    pcp101_odBoxOk 3
      ⟨1227, 1291, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_54 :
    pcp101_odBoxOk 3
      ⟨1291, 1355, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_55 :
    pcp101_odBoxOk 3
      ⟨1355, 1419, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_56 :
    pcp101_odBoxOk 3
      ⟨1419, 1483, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_57 :
    pcp101_odBoxOk 3
      ⟨1483, 1547, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_58 :
    pcp101_odBoxOk 3
      ⟨1547, 1611, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_59 :
    pcp101_odBoxOk 3
      ⟨1611, 1675, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_60 :
    pcp101_odBoxOk 3
      ⟨1675, 1739, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_61 :
    pcp101_odBoxOk 3
      ⟨1739, 1803, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_62 :
    pcp101_odBoxOk 3
      ⟨1803, 1867, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_63 :
    pcp101_odBoxOk 3
      ⟨1867, 1931, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_64 :
    pcp101_odBoxOk 3
      ⟨1931, 1995, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_65 :
    pcp101_odBoxOk 3
      ⟨1995, 2123, 64, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_66 :
    pcp101_odBoxOk 3
      ⟨2123, 2251, 64, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_67 :
    pcp101_odBoxOk 3
      ⟨2251, 2379, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_68 :
    pcp101_odBoxOk 3
      ⟨2379, 2507, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_69 :
    pcp101_odBoxOk 3
      ⟨2507, 2635, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_70 :
    pcp101_odBoxOk 3
      ⟨2635, 2763, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_71 :
    pcp101_odBoxOk 3
      ⟨2763, 2891, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od3_s0_72 :
    pcp101_odBoxOk 3
      ⟨2891, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp101_od3_s0_boxes : List OddFastBox :=
  [⟨344, 345, 64, 43, 15, 1, false⟩, ⟨345, 347, 64, 43, 14, 1, false⟩,
   ⟨347, 349, 64, 43, 11, 1, false⟩, ⟨349, 351, 64, 43, 10, 1, false⟩,
   ⟨351, 355, 64, 43, 13, 1, false⟩, ⟨355, 359, 64, 43, 10, 1, false⟩,
   ⟨359, 363, 64, 43, 10, 1, false⟩, ⟨363, 367, 64, 43, 9, 1, false⟩,
   ⟨367, 371, 64, 43, 9, 1, false⟩, ⟨371, 375, 64, 43, 9, 1, false⟩,
   ⟨375, 379, 64, 43, 8, 1, false⟩, ⟨379, 387, 64, 43, 10, 1, false⟩,
   ⟨387, 395, 64, 42, 9, 1, false⟩, ⟨395, 403, 64, 42, 8, 1, false⟩,
   ⟨403, 411, 64, 42, 8, 1, false⟩, ⟨411, 419, 64, 42, 8, 1, false⟩,
   ⟨419, 427, 64, 42, 7, 1, false⟩, ⟨427, 435, 64, 42, 7, 1, false⟩,
   ⟨435, 443, 64, 42, 7, 1, false⟩, ⟨443, 451, 64, 42, 7, 1, false⟩,
   ⟨451, 459, 64, 41, 7, 1, false⟩, ⟨459, 475, 64, 41, 9, 1, false⟩,
   ⟨475, 491, 64, 41, 8, 1, false⟩, ⟨491, 507, 64, 41, 7, 1, false⟩,
   ⟨507, 523, 64, 41, 7, 1, false⟩, ⟨523, 539, 64, 40, 7, 1, false⟩,
   ⟨539, 555, 64, 40, 6, 1, false⟩, ⟨555, 571, 64, 40, 6, 1, false⟩,
   ⟨571, 587, 64, 40, 6, 1, false⟩, ⟨587, 603, 64, 39, 6, 1, false⟩,
   ⟨603, 619, 64, 39, 6, 1, false⟩, ⟨619, 635, 64, 39, 6, 1, false⟩,
   ⟨635, 651, 64, 39, 5, 1, false⟩, ⟨651, 667, 64, 38, 5, 1, false⟩,
   ⟨667, 683, 64, 38, 5, 1, false⟩, ⟨683, 699, 64, 38, 5, 1, false⟩,
   ⟨699, 715, 64, 38, 5, 1, false⟩, ⟨715, 747, 64, 37, 8, 1, false⟩,
   ⟨747, 779, 64, 37, 7, 1, false⟩, ⟨779, 811, 64, 36, 6, 1, false⟩,
   ⟨811, 843, 64, 36, 6, 1, false⟩, ⟨843, 875, 64, 35, 6, 1, false⟩,
   ⟨875, 907, 64, 35, 5, 1, false⟩, ⟨907, 939, 64, 34, 5, 1, false⟩,
   ⟨939, 971, 64, 34, 5, 1, false⟩, ⟨971, 1003, 64, 33, 5, 1, false⟩,
   ⟨1003, 1035, 64, 33, 5, 1, false⟩, ⟨1035, 1067, 64, 32, 5, 1, false⟩,
   ⟨1067, 1099, 64, 32, 5, 1, false⟩, ⟨1099, 1131, 64, 31, 5, 1, false⟩,
   ⟨1131, 1163, 64, 31, 6, 0, false⟩, ⟨1163, 1195, 64, 30, 6, 0, false⟩,
   ⟨1195, 1227, 64, 30, 5, 0, false⟩, ⟨1227, 1291, 64, 29, 7, 1, false⟩,
   ⟨1291, 1355, 64, 28, 6, 1, false⟩, ⟨1355, 1419, 64, 27, 5, 1, false⟩,
   ⟨1419, 1483, 64, 26, 6, 0, false⟩, ⟨1483, 1547, 64, 25, 5, 0, false⟩,
   ⟨1547, 1611, 64, 24, 5, 0, false⟩, ⟨1611, 1675, 64, 23, 5, 0, false⟩,
   ⟨1675, 1739, 64, 22, 5, 0, false⟩, ⟨1739, 1803, 64, 21, 4, 0, false⟩,
   ⟨1803, 1867, 64, 20, 4, 0, false⟩, ⟨1867, 1931, 64, 19, 4, 0, false⟩,
   ⟨1931, 1995, 64, 18, 4, 0, false⟩, ⟨1995, 2123, 64, 17, 7, 1, false⟩,
   ⟨2123, 2251, 64, 15, 6, 0, false⟩, ⟨2251, 2379, 64, 13, 6, 0, false⟩,
   ⟨2379, 2507, 64, 11, 5, 0, false⟩, ⟨2507, 2635, 64, 9, 5, 0, false⟩,
   ⟨2635, 2763, 64, 7, 4, 0, false⟩, ⟨2763, 2891, 64, 5, 4, 0, false⟩,
   ⟨2891, 3072, 64, 3, 3, 0, false⟩]
theorem pcp101_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 3 48 1 3072 64 344 64 pcp101_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od3_s0_72 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od3_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 3
        344 64 3072 64) :=
  pcp101_oddSeg 3 344 64 (by decide) 3072 64 (by decide)
    pcp101_od3_s0_boxes rfl pcp101_od3_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
