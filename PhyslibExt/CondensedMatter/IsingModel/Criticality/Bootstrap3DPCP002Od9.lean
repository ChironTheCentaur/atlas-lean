/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 9 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od9_s0_0 :
    pcp002_odBoxOk 9
      ⟨80, 81, 8, 38, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_1 :
    pcp002_odBoxOk 9
      ⟨81, 82, 8, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_2 :
    pcp002_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_3 :
    pcp002_odBoxOk 9
      ⟨165, 166, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_4 :
    pcp002_odBoxOk 9
      ⟨166, 167, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_5 :
    pcp002_odBoxOk 9
      ⟨167, 168, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_6 :
    pcp002_odBoxOk 9
      ⟨168, 169, 16, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_7 :
    pcp002_odBoxOk 9
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_8 :
    pcp002_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_9 :
    pcp002_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_10 :
    pcp002_odBoxOk 9
      ⟨682, 683, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_11 :
    pcp002_odBoxOk 9
      ⟨683, 684, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_12 :
    pcp002_odBoxOk 9
      ⟨684, 685, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_13 :
    pcp002_odBoxOk 9
      ⟨685, 686, 64, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_14 :
    pcp002_odBoxOk 9
      ⟨686, 687, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_15 :
    pcp002_odBoxOk 9
      ⟨687, 688, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_16 :
    pcp002_odBoxOk 9
      ⟨344, 345, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_17 :
    pcp002_odBoxOk 9
      ⟨345, 346, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_18 :
    pcp002_odBoxOk 9
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_19 :
    pcp002_odBoxOk 9
      ⟨347, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_20 :
    pcp002_odBoxOk 9
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_21 :
    pcp002_odBoxOk 9
      ⟨351, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_22 :
    pcp002_odBoxOk 9
      ⟨353, 355, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_23 :
    pcp002_odBoxOk 9
      ⟨355, 359, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_24 :
    pcp002_odBoxOk 9
      ⟨359, 363, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_25 :
    pcp002_odBoxOk 9
      ⟨363, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_26 :
    pcp002_odBoxOk 9
      ⟨367, 371, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_27 :
    pcp002_odBoxOk 9
      ⟨371, 375, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_28 :
    pcp002_odBoxOk 9
      ⟨375, 383, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_29 :
    pcp002_odBoxOk 9
      ⟨383, 391, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_30 :
    pcp002_odBoxOk 9
      ⟨391, 399, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_31 :
    pcp002_odBoxOk 9
      ⟨399, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_32 :
    pcp002_odBoxOk 9
      ⟨407, 415, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_33 :
    pcp002_odBoxOk 9
      ⟨415, 423, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_34 :
    pcp002_odBoxOk 9
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_35 :
    pcp002_odBoxOk 9
      ⟨431, 439, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_36 :
    pcp002_odBoxOk 9
      ⟨439, 447, 32, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_37 :
    pcp002_odBoxOk 9
      ⟨447, 463, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_38 :
    pcp002_odBoxOk 9
      ⟨463, 479, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_39 :
    pcp002_odBoxOk 9
      ⟨479, 495, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_40 :
    pcp002_odBoxOk 9
      ⟨495, 511, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_41 :
    pcp002_odBoxOk 9
      ⟨511, 527, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_42 :
    pcp002_odBoxOk 9
      ⟨527, 543, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_43 :
    pcp002_odBoxOk 9
      ⟨543, 559, 32, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_44 :
    pcp002_odBoxOk 9
      ⟨559, 575, 32, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_45 :
    pcp002_odBoxOk 9
      ⟨575, 591, 32, 31, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_46 :
    pcp002_odBoxOk 9
      ⟨591, 607, 32, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_47 :
    pcp002_odBoxOk 9
      ⟨607, 623, 32, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_48 :
    pcp002_odBoxOk 9
      ⟨623, 639, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_49 :
    pcp002_odBoxOk 9
      ⟨639, 655, 32, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_50 :
    pcp002_odBoxOk 9
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_51 :
    pcp002_odBoxOk 9
      ⟨671, 687, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_52 :
    pcp002_odBoxOk 9
      ⟨687, 703, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_53 :
    pcp002_odBoxOk 9
      ⟨703, 719, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_54 :
    pcp002_odBoxOk 9
      ⟨719, 751, 32, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_55 :
    pcp002_odBoxOk 9
      ⟨751, 783, 32, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_56 :
    pcp002_odBoxOk 9
      ⟨783, 815, 32, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_57 :
    pcp002_odBoxOk 9
      ⟨815, 847, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_58 :
    pcp002_odBoxOk 9
      ⟨847, 879, 32, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_59 :
    pcp002_odBoxOk 9
      ⟨879, 911, 32, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_60 :
    pcp002_odBoxOk 9
      ⟨911, 943, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_61 :
    pcp002_odBoxOk 9
      ⟨943, 975, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_62 :
    pcp002_odBoxOk 9
      ⟨975, 1007, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_63 :
    pcp002_odBoxOk 9
      ⟨1007, 1039, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_64 :
    pcp002_odBoxOk 9
      ⟨1039, 1071, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_65 :
    pcp002_odBoxOk 9
      ⟨1071, 1103, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_66 :
    pcp002_odBoxOk 9
      ⟨1103, 1135, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_67 :
    pcp002_odBoxOk 9
      ⟨1135, 1167, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_68 :
    pcp002_odBoxOk 9
      ⟨1167, 1199, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_69 :
    pcp002_odBoxOk 9
      ⟨1199, 1263, 32, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_70 :
    pcp002_odBoxOk 9
      ⟨1263, 1327, 32, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_71 :
    pcp002_odBoxOk 9
      ⟨1327, 1391, 32, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_72 :
    pcp002_odBoxOk 9
      ⟨1391, 1455, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od9_s0_73 :
    pcp002_odBoxOk 9
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp002_od9_s0_boxes : List OddFastBox :=
  [⟨80, 81, 8, 38, 12, 4, true⟩, ⟨81, 82, 8, 38, 9, 1, true⟩, ⟨164, 165, 16, 38, 8, 1, true⟩,
   ⟨165, 166, 16, 38, 8, 1, true⟩, ⟨166, 167, 16, 38, 8, 1, true⟩, ⟨167, 168, 16, 38, 9, 1, true⟩,
   ⟨168, 169, 16, 38, 13, 1, false⟩, ⟨338, 339, 32, 38, 9, 1, false⟩,
   ⟨339, 340, 32, 38, 10, 1, false⟩, ⟨340, 341, 32, 38, 12, 1, false⟩,
   ⟨682, 683, 64, 38, 11, 1, false⟩, ⟨683, 684, 64, 38, 12, 1, false⟩,
   ⟨684, 685, 64, 38, 14, 1, false⟩, ⟨685, 686, 64, 38, 14, 1, false⟩,
   ⟨686, 687, 64, 38, 12, 1, false⟩, ⟨687, 688, 64, 38, 11, 1, false⟩,
   ⟨344, 345, 32, 38, 12, 1, false⟩, ⟨345, 346, 32, 38, 10, 1, false⟩,
   ⟨346, 347, 32, 38, 9, 1, false⟩, ⟨347, 349, 32, 38, 10, 1, false⟩,
   ⟨349, 351, 32, 38, 9, 1, false⟩, ⟨351, 353, 32, 38, 8, 1, false⟩,
   ⟨353, 355, 32, 37, 7, 1, false⟩, ⟨355, 359, 32, 37, 9, 1, false⟩,
   ⟨359, 363, 32, 37, 8, 1, false⟩, ⟨363, 367, 32, 37, 7, 1, false⟩,
   ⟨367, 371, 32, 37, 7, 1, false⟩, ⟨371, 375, 32, 37, 6, 1, false⟩,
   ⟨375, 383, 32, 37, 9, 1, false⟩, ⟨383, 391, 32, 37, 7, 1, false⟩,
   ⟨391, 399, 32, 36, 7, 1, false⟩, ⟨399, 407, 32, 36, 6, 1, false⟩,
   ⟨407, 415, 32, 36, 6, 1, false⟩, ⟨415, 423, 32, 36, 6, 1, false⟩,
   ⟨423, 431, 32, 35, 6, 1, false⟩, ⟨431, 439, 32, 35, 5, 1, false⟩,
   ⟨439, 447, 32, 35, 5, 1, false⟩, ⟨447, 463, 32, 35, 8, 1, false⟩,
   ⟨463, 479, 32, 34, 7, 1, false⟩, ⟨479, 495, 32, 34, 6, 1, false⟩,
   ⟨495, 511, 32, 33, 6, 1, false⟩, ⟨511, 527, 32, 33, 6, 1, false⟩,
   ⟨527, 543, 32, 32, 6, 1, false⟩, ⟨543, 559, 32, 32, 5, 1, false⟩,
   ⟨559, 575, 32, 31, 5, 1, false⟩, ⟨575, 591, 32, 31, 10, 0, false⟩,
   ⟨591, 607, 32, 30, 7, 0, false⟩, ⟨607, 623, 32, 30, 6, 0, false⟩,
   ⟨623, 639, 32, 29, 6, 0, false⟩, ⟨639, 655, 32, 29, 6, 0, false⟩,
   ⟨655, 671, 32, 28, 5, 0, false⟩, ⟨671, 687, 32, 28, 5, 0, false⟩,
   ⟨687, 703, 32, 27, 5, 0, false⟩, ⟨703, 719, 32, 27, 5, 0, false⟩,
   ⟨719, 751, 32, 26, 7, 1, false⟩, ⟨751, 783, 32, 25, 6, 1, false⟩,
   ⟨783, 815, 32, 24, 8, 0, false⟩, ⟨815, 847, 32, 23, 6, 0, false⟩,
   ⟨847, 879, 32, 22, 6, 0, false⟩, ⟨879, 911, 32, 21, 6, 0, false⟩,
   ⟨911, 943, 32, 20, 5, 0, false⟩, ⟨943, 975, 32, 19, 5, 0, false⟩,
   ⟨975, 1007, 32, 18, 5, 0, false⟩, ⟨1007, 1039, 32, 17, 5, 0, false⟩,
   ⟨1039, 1071, 32, 16, 5, 0, false⟩, ⟨1071, 1103, 32, 15, 5, 0, false⟩,
   ⟨1103, 1135, 32, 14, 5, 0, false⟩, ⟨1135, 1167, 32, 13, 5, 0, false⟩,
   ⟨1167, 1199, 32, 12, 5, 0, false⟩, ⟨1199, 1263, 32, 11, 7, 1, false⟩,
   ⟨1263, 1327, 32, 9, 6, 0, false⟩, ⟨1327, 1391, 32, 7, 6, 0, false⟩,
   ⟨1391, 1455, 32, 5, 5, 0, false⟩, ⟨1455, 1536, 32, 3, 3, 0, false⟩]
theorem pcp002_od9_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 9 48 1 1536 32 80 8 pcp002_od9_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od9_s0_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od9_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 9
        80 8 1536 32) :=
  pcp002_oddSeg 9 80 8 (by decide) 1536 32 (by decide)
    pcp002_od9_s0_boxes rfl pcp002_od9_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
