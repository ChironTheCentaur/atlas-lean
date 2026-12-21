/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP005Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp005_od2_s0_0 :
    pcp005_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od2_s0_1 :
    pcp005_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od2_s0_2 :
    pcp005_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp005_od2_s0_3 :
    pcp005_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od2_s0_4 :
    pcp005_odBoxOk 2
      ⟨206, 207, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od2_s0_5 :
    pcp005_odBoxOk 2
      ⟨414, 415, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od2_s0_6 :
    pcp005_odBoxOk 2
      ⟨415, 416, 128, 45, 16, 4, true⟩ = true := by
  decide +kernel
def pcp005_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨206, 207, 64, 45, 14, 1, true⟩,
   ⟨414, 415, 128, 45, 15, 1, true⟩, ⟨415, 416, 128, 45, 16, 4, true⟩]
theorem pcp005_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 2 48 1 416 128 48 16 pcp005_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp005_od2_s0 :
    OnRect 1027 1030 2460 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp005_alpha 48 1 2
        48 16 416 128) :=
  pcp005_oddSeg 2 48 16 (by decide) 416 128 (by decide)
    pcp005_od2_s0_boxes rfl pcp005_od2_s0_ok

theorem pcp005_od2_s1_0 :
    pcp005_odBoxOk 2
      ⟨602, 603, 128, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_1 :
    pcp005_odBoxOk 2
      ⟨603, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_2 :
    pcp005_odBoxOk 2
      ⟨605, 609, 128, 44, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_3 :
    pcp005_odBoxOk 2
      ⟨609, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_4 :
    pcp005_odBoxOk 2
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_5 :
    pcp005_odBoxOk 2
      ⟨617, 621, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_6 :
    pcp005_odBoxOk 2
      ⟨621, 629, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_7 :
    pcp005_odBoxOk 2
      ⟨629, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_8 :
    pcp005_odBoxOk 2
      ⟨637, 645, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_9 :
    pcp005_odBoxOk 2
      ⟨645, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_10 :
    pcp005_odBoxOk 2
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_11 :
    pcp005_odBoxOk 2
      ⟨661, 669, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_12 :
    pcp005_odBoxOk 2
      ⟨669, 677, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_13 :
    pcp005_odBoxOk 2
      ⟨677, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_14 :
    pcp005_odBoxOk 2
      ⟨693, 709, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_15 :
    pcp005_odBoxOk 2
      ⟨709, 725, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_16 :
    pcp005_odBoxOk 2
      ⟨725, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_17 :
    pcp005_odBoxOk 2
      ⟨741, 757, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_18 :
    pcp005_odBoxOk 2
      ⟨757, 773, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_19 :
    pcp005_odBoxOk 2
      ⟨773, 789, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_20 :
    pcp005_odBoxOk 2
      ⟨789, 805, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_21 :
    pcp005_odBoxOk 2
      ⟨805, 821, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_22 :
    pcp005_odBoxOk 2
      ⟨821, 853, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_23 :
    pcp005_odBoxOk 2
      ⟨853, 885, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_24 :
    pcp005_odBoxOk 2
      ⟨885, 917, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_25 :
    pcp005_odBoxOk 2
      ⟨917, 949, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_26 :
    pcp005_odBoxOk 2
      ⟨949, 981, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_27 :
    pcp005_odBoxOk 2
      ⟨981, 1013, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_28 :
    pcp005_odBoxOk 2
      ⟨1013, 1045, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_29 :
    pcp005_odBoxOk 2
      ⟨1045, 1077, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_30 :
    pcp005_odBoxOk 2
      ⟨1077, 1109, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_31 :
    pcp005_odBoxOk 2
      ⟨1109, 1141, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_32 :
    pcp005_odBoxOk 2
      ⟨1141, 1173, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_33 :
    pcp005_odBoxOk 2
      ⟨1173, 1205, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_34 :
    pcp005_odBoxOk 2
      ⟨1205, 1237, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_35 :
    pcp005_odBoxOk 2
      ⟨1237, 1301, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_36 :
    pcp005_odBoxOk 2
      ⟨1301, 1365, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_37 :
    pcp005_odBoxOk 2
      ⟨1365, 1429, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_38 :
    pcp005_odBoxOk 2
      ⟨1429, 1493, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_39 :
    pcp005_odBoxOk 2
      ⟨1493, 1557, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_40 :
    pcp005_odBoxOk 2
      ⟨1557, 1621, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_41 :
    pcp005_odBoxOk 2
      ⟨1621, 1685, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_42 :
    pcp005_odBoxOk 2
      ⟨1685, 1749, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_43 :
    pcp005_odBoxOk 2
      ⟨1749, 1813, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_44 :
    pcp005_odBoxOk 2
      ⟨1813, 1877, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_45 :
    pcp005_odBoxOk 2
      ⟨1877, 1941, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_46 :
    pcp005_odBoxOk 2
      ⟨1941, 2005, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_47 :
    pcp005_odBoxOk 2
      ⟨2005, 2069, 128, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_48 :
    pcp005_odBoxOk 2
      ⟨2069, 2197, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_49 :
    pcp005_odBoxOk 2
      ⟨2197, 2325, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_50 :
    pcp005_odBoxOk 2
      ⟨2325, 2453, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_51 :
    pcp005_odBoxOk 2
      ⟨2453, 2581, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_52 :
    pcp005_odBoxOk 2
      ⟨2581, 2709, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_53 :
    pcp005_odBoxOk 2
      ⟨2709, 2837, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_54 :
    pcp005_odBoxOk 2
      ⟨2837, 2965, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_55 :
    pcp005_odBoxOk 2
      ⟨2965, 3093, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_56 :
    pcp005_odBoxOk 2
      ⟨3093, 3221, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_57 :
    pcp005_odBoxOk 2
      ⟨3221, 3349, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_58 :
    pcp005_odBoxOk 2
      ⟨3349, 3477, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_59 :
    pcp005_odBoxOk 2
      ⟨3477, 3733, 128, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_60 :
    pcp005_odBoxOk 2
      ⟨3733, 3989, 128, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_61 :
    pcp005_odBoxOk 2
      ⟨3989, 4245, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_62 :
    pcp005_odBoxOk 2
      ⟨4245, 4501, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_63 :
    pcp005_odBoxOk 2
      ⟨4501, 4757, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_64 :
    pcp005_odBoxOk 2
      ⟨4757, 5013, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_65 :
    pcp005_odBoxOk 2
      ⟨5013, 5269, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_66 :
    pcp005_odBoxOk 2
      ⟨5269, 5525, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_67 :
    pcp005_odBoxOk 2
      ⟨5525, 5781, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od2_s1_68 :
    pcp005_odBoxOk 2
      ⟨5781, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp005_od2_s1_boxes : List OddFastBox :=
  [⟨602, 603, 128, 44, 15, 2, false⟩, ⟨603, 605, 128, 44, 15, 1, false⟩,
   ⟨605, 609, 128, 44, 14, 2, false⟩, ⟨609, 613, 128, 44, 12, 1, false⟩,
   ⟨613, 617, 128, 44, 11, 1, false⟩, ⟨617, 621, 128, 44, 11, 1, false⟩,
   ⟨621, 629, 128, 44, 13, 1, false⟩, ⟨629, 637, 128, 44, 11, 1, false⟩,
   ⟨637, 645, 128, 44, 11, 1, false⟩, ⟨645, 653, 128, 43, 10, 1, false⟩,
   ⟨653, 661, 128, 43, 10, 1, false⟩, ⟨661, 669, 128, 43, 9, 1, false⟩,
   ⟨669, 677, 128, 43, 9, 1, false⟩, ⟨677, 693, 128, 43, 11, 1, false⟩,
   ⟨693, 709, 128, 43, 10, 1, false⟩, ⟨709, 725, 128, 43, 9, 1, false⟩,
   ⟨725, 741, 128, 43, 9, 1, false⟩, ⟨741, 757, 128, 43, 8, 1, false⟩,
   ⟨757, 773, 128, 43, 8, 1, false⟩, ⟨773, 789, 128, 42, 7, 1, false⟩,
   ⟨789, 805, 128, 42, 7, 1, false⟩, ⟨805, 821, 128, 42, 7, 1, false⟩,
   ⟨821, 853, 128, 42, 10, 1, false⟩, ⟨853, 885, 128, 42, 8, 1, false⟩,
   ⟨885, 917, 128, 42, 8, 1, false⟩, ⟨917, 949, 128, 41, 7, 1, false⟩,
   ⟨949, 981, 128, 41, 7, 1, false⟩, ⟨981, 1013, 128, 41, 7, 1, false⟩,
   ⟨1013, 1045, 128, 41, 7, 1, false⟩, ⟨1045, 1077, 128, 40, 6, 1, false⟩,
   ⟨1077, 1109, 128, 40, 6, 1, false⟩, ⟨1109, 1141, 128, 40, 6, 1, false⟩,
   ⟨1141, 1173, 128, 40, 5, 1, false⟩, ⟨1173, 1205, 128, 39, 5, 1, false⟩,
   ⟨1205, 1237, 128, 39, 5, 1, false⟩, ⟨1237, 1301, 128, 39, 9, 1, false⟩,
   ⟨1301, 1365, 128, 38, 7, 1, false⟩, ⟨1365, 1429, 128, 38, 7, 1, false⟩,
   ⟨1429, 1493, 128, 37, 6, 1, false⟩, ⟨1493, 1557, 128, 37, 6, 1, false⟩,
   ⟨1557, 1621, 128, 36, 5, 1, false⟩, ⟨1621, 1685, 128, 36, 5, 1, false⟩,
   ⟨1685, 1749, 128, 35, 5, 1, false⟩, ⟨1749, 1813, 128, 35, 5, 1, false⟩,
   ⟨1813, 1877, 128, 34, 5, 1, false⟩, ⟨1877, 1941, 128, 34, 5, 1, false⟩,
   ⟨1941, 2005, 128, 33, 5, 1, false⟩, ⟨2005, 2069, 128, 33, 4, 1, false⟩,
   ⟨2069, 2197, 128, 32, 8, 1, false⟩, ⟨2197, 2325, 128, 31, 6, 1, false⟩,
   ⟨2325, 2453, 128, 30, 5, 1, false⟩, ⟨2453, 2581, 128, 29, 5, 1, false⟩,
   ⟨2581, 2709, 128, 28, 6, 0, false⟩, ⟨2709, 2837, 128, 27, 5, 0, false⟩,
   ⟨2837, 2965, 128, 26, 5, 0, false⟩, ⟨2965, 3093, 128, 25, 5, 0, false⟩,
   ⟨3093, 3221, 128, 24, 4, 0, false⟩, ⟨3221, 3349, 128, 23, 4, 0, false⟩,
   ⟨3349, 3477, 128, 22, 4, 0, false⟩, ⟨3477, 3733, 128, 21, 7, 1, false⟩,
   ⟨3733, 3989, 128, 19, 6, 0, false⟩, ⟨3989, 4245, 128, 17, 5, 0, false⟩,
   ⟨4245, 4501, 128, 15, 5, 0, false⟩, ⟨4501, 4757, 128, 13, 5, 0, false⟩,
   ⟨4757, 5013, 128, 11, 5, 0, false⟩, ⟨5013, 5269, 128, 9, 4, 0, false⟩,
   ⟨5269, 5525, 128, 7, 4, 0, false⟩, ⟨5525, 5781, 128, 5, 4, 0, false⟩,
   ⟨5781, 6144, 128, 3, 3, 0, false⟩]
theorem pcp005_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 2 48 1 6144 128 602 128 pcp005_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od2_s1_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp005_od2_s1 :
    OnRect 1027 1030 2460 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp005_alpha 48 1 2
        602 128 6144 128) :=
  pcp005_oddSeg 2 602 128 (by decide) 6144 128 (by decide)
    pcp005_od2_s1_boxes rfl pcp005_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
