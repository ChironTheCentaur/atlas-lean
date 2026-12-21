/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od4_s0_0 :
    pcp013_odBoxOk 4
      ⟨40, 41, 8, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_1 :
    pcp013_odBoxOk 4
      ⟨41, 42, 8, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_2 :
    pcp013_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_3 :
    pcp013_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_4 :
    pcp013_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_5 :
    pcp013_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_6 :
    pcp013_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_7 :
    pcp013_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_8 :
    pcp013_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_9 :
    pcp013_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_10 :
    pcp013_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_11 :
    pcp013_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_12 :
    pcp013_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_13 :
    pcp013_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_14 :
    pcp013_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_15 :
    pcp013_odBoxOk 4
      ⟨189, 190, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_16 :
    pcp013_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_17 :
    pcp013_odBoxOk 4
      ⟨381, 382, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_18 :
    pcp013_odBoxOk 4
      ⟨764, 765, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_19 :
    pcp013_odBoxOk 4
      ⟨1530, 1531, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_20 :
    pcp013_odBoxOk 4
      ⟨3062, 3063, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_21 :
    pcp013_odBoxOk 4
      ⟨6126, 6127, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s0_22 :
    pcp013_odBoxOk 4
      ⟨6127, 6128, 1024, 49, 18, 2, false⟩ = true := by
  decide +kernel
def pcp013_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 13, 4, true⟩, ⟨41, 42, 8, 43, 13, 4, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩,
   ⟨85, 86, 16, 43, 9, 1, true⟩, ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩,
   ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 10, 1, false⟩, ⟨90, 91, 16, 43, 10, 1, false⟩,
   ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨184, 185, 32, 43, 9, 1, false⟩,
   ⟨185, 186, 32, 43, 10, 1, false⟩, ⟨186, 187, 32, 43, 10, 1, false⟩,
   ⟨187, 188, 32, 43, 11, 1, false⟩, ⟨188, 189, 32, 43, 11, 1, false⟩,
   ⟨189, 190, 32, 43, 13, 1, false⟩, ⟨380, 381, 64, 43, 11, 1, false⟩,
   ⟨381, 382, 64, 43, 13, 1, false⟩, ⟨764, 765, 128, 43, 13, 1, false⟩,
   ⟨1530, 1531, 256, 49, 13, 1, false⟩, ⟨3062, 3063, 512, 49, 14, 1, false⟩,
   ⟨6126, 6127, 1024, 49, 15, 1, false⟩, ⟨6127, 6128, 1024, 49, 18, 2, false⟩]
theorem pcp013_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 4 48 1 6128 1024 40 8 pcp013_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od4_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 4
        40 8 6128 1024) :=
  pcp013_oddSeg 4 40 8 (by decide) 6128 1024 (by decide)
    pcp013_od4_s0_boxes rfl pcp013_od4_s0_ok

theorem pcp013_od4_s1_0 :
    pcp013_odBoxOk 4
      ⟨3200, 3201, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_1 :
    pcp013_odBoxOk 4
      ⟨3201, 3203, 512, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_2 :
    pcp013_odBoxOk 4
      ⟨3203, 3207, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_3 :
    pcp013_odBoxOk 4
      ⟨3207, 3215, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_4 :
    pcp013_odBoxOk 4
      ⟨3215, 3231, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_5 :
    pcp013_odBoxOk 4
      ⟨3231, 3247, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_6 :
    pcp013_odBoxOk 4
      ⟨3247, 3263, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_7 :
    pcp013_odBoxOk 4
      ⟨3263, 3279, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_8 :
    pcp013_odBoxOk 4
      ⟨3279, 3295, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_9 :
    pcp013_odBoxOk 4
      ⟨3295, 3311, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_10 :
    pcp013_odBoxOk 4
      ⟨3311, 3343, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_11 :
    pcp013_odBoxOk 4
      ⟨3343, 3375, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_12 :
    pcp013_odBoxOk 4
      ⟨3375, 3407, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_13 :
    pcp013_odBoxOk 4
      ⟨3407, 3439, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_14 :
    pcp013_odBoxOk 4
      ⟨3439, 3471, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_15 :
    pcp013_odBoxOk 4
      ⟨3471, 3503, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_16 :
    pcp013_odBoxOk 4
      ⟨3503, 3535, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_17 :
    pcp013_odBoxOk 4
      ⟨3535, 3567, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_18 :
    pcp013_odBoxOk 4
      ⟨3567, 3599, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_19 :
    pcp013_odBoxOk 4
      ⟨3599, 3631, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_20 :
    pcp013_odBoxOk 4
      ⟨3631, 3663, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_21 :
    pcp013_odBoxOk 4
      ⟨3663, 3695, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_22 :
    pcp013_odBoxOk 4
      ⟨3695, 3727, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_23 :
    pcp013_odBoxOk 4
      ⟨3727, 3759, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_24 :
    pcp013_odBoxOk 4
      ⟨3759, 3791, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_25 :
    pcp013_odBoxOk 4
      ⟨3791, 3855, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_26 :
    pcp013_odBoxOk 4
      ⟨3855, 3919, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_27 :
    pcp013_odBoxOk 4
      ⟨3919, 3983, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_28 :
    pcp013_odBoxOk 4
      ⟨3983, 4047, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_29 :
    pcp013_odBoxOk 4
      ⟨4047, 4111, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_30 :
    pcp013_odBoxOk 4
      ⟨4111, 4175, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_31 :
    pcp013_odBoxOk 4
      ⟨4175, 4239, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_32 :
    pcp013_odBoxOk 4
      ⟨4239, 4303, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_33 :
    pcp013_odBoxOk 4
      ⟨4303, 4367, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_34 :
    pcp013_odBoxOk 4
      ⟨4367, 4431, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_35 :
    pcp013_odBoxOk 4
      ⟨4431, 4495, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_36 :
    pcp013_odBoxOk 4
      ⟨4495, 4559, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_37 :
    pcp013_odBoxOk 4
      ⟨4559, 4623, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_38 :
    pcp013_odBoxOk 4
      ⟨4623, 4687, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_39 :
    pcp013_odBoxOk 4
      ⟨4687, 4751, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_40 :
    pcp013_odBoxOk 4
      ⟨4751, 4815, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_41 :
    pcp013_odBoxOk 4
      ⟨4815, 4879, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_42 :
    pcp013_odBoxOk 4
      ⟨4879, 4943, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_43 :
    pcp013_odBoxOk 4
      ⟨4943, 5007, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_44 :
    pcp013_odBoxOk 4
      ⟨5007, 5071, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_45 :
    pcp013_odBoxOk 4
      ⟨5071, 5135, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_46 :
    pcp013_odBoxOk 4
      ⟨5135, 5199, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_47 :
    pcp013_odBoxOk 4
      ⟨5199, 5263, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_48 :
    pcp013_odBoxOk 4
      ⟨5263, 5327, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_49 :
    pcp013_odBoxOk 4
      ⟨5327, 5391, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_50 :
    pcp013_odBoxOk 4
      ⟨5391, 5455, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_51 :
    pcp013_odBoxOk 4
      ⟨5455, 5519, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_52 :
    pcp013_odBoxOk 4
      ⟨5519, 5583, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_53 :
    pcp013_odBoxOk 4
      ⟨5583, 5647, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_54 :
    pcp013_odBoxOk 4
      ⟨5647, 5711, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_55 :
    pcp013_odBoxOk 4
      ⟨5711, 5775, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_56 :
    pcp013_odBoxOk 4
      ⟨5775, 5839, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_57 :
    pcp013_odBoxOk 4
      ⟨5839, 5903, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_58 :
    pcp013_odBoxOk 4
      ⟨5903, 5967, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_59 :
    pcp013_odBoxOk 4
      ⟨5967, 6031, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_60 :
    pcp013_odBoxOk 4
      ⟨6031, 6095, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_61 :
    pcp013_odBoxOk 4
      ⟨6095, 6159, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_62 :
    pcp013_odBoxOk 4
      ⟨6159, 6223, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_63 :
    pcp013_odBoxOk 4
      ⟨6223, 6287, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_64 :
    pcp013_odBoxOk 4
      ⟨6287, 6351, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_65 :
    pcp013_odBoxOk 4
      ⟨6351, 6415, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_66 :
    pcp013_odBoxOk 4
      ⟨6415, 6479, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_67 :
    pcp013_odBoxOk 4
      ⟨6479, 6607, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_68 :
    pcp013_odBoxOk 4
      ⟨6607, 6735, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_69 :
    pcp013_odBoxOk 4
      ⟨6735, 6863, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_70 :
    pcp013_odBoxOk 4
      ⟨6863, 6991, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_71 :
    pcp013_odBoxOk 4
      ⟨6991, 7119, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_72 :
    pcp013_odBoxOk 4
      ⟨7119, 7247, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_73 :
    pcp013_odBoxOk 4
      ⟨7247, 7375, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_74 :
    pcp013_odBoxOk 4
      ⟨7375, 7503, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_75 :
    pcp013_odBoxOk 4
      ⟨7503, 7631, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_76 :
    pcp013_odBoxOk 4
      ⟨7631, 7759, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_77 :
    pcp013_odBoxOk 4
      ⟨7759, 7887, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_78 :
    pcp013_odBoxOk 4
      ⟨7887, 8015, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_79 :
    pcp013_odBoxOk 4
      ⟨8015, 8143, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_80 :
    pcp013_odBoxOk 4
      ⟨8143, 8271, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_81 :
    pcp013_odBoxOk 4
      ⟨8271, 8399, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_82 :
    pcp013_odBoxOk 4
      ⟨8399, 8527, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_83 :
    pcp013_odBoxOk 4
      ⟨8527, 8655, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_84 :
    pcp013_odBoxOk 4
      ⟨8655, 8911, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_85 :
    pcp013_odBoxOk 4
      ⟨8911, 9167, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_86 :
    pcp013_odBoxOk 4
      ⟨9167, 9423, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_87 :
    pcp013_odBoxOk 4
      ⟨9423, 9679, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_88 :
    pcp013_odBoxOk 4
      ⟨9679, 9935, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_89 :
    pcp013_odBoxOk 4
      ⟨9935, 10191, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_90 :
    pcp013_odBoxOk 4
      ⟨10191, 10447, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_91 :
    pcp013_odBoxOk 4
      ⟨10447, 10703, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_92 :
    pcp013_odBoxOk 4
      ⟨10703, 10959, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_93 :
    pcp013_odBoxOk 4
      ⟨10959, 11215, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_94 :
    pcp013_odBoxOk 4
      ⟨11215, 11471, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_95 :
    pcp013_odBoxOk 4
      ⟨11471, 11727, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_96 :
    pcp013_odBoxOk 4
      ⟨11727, 11983, 512, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_97 :
    pcp013_odBoxOk 4
      ⟨11983, 12239, 512, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_98 :
    pcp013_odBoxOk 4
      ⟨12239, 12495, 512, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_99 :
    pcp013_odBoxOk 4
      ⟨12495, 12751, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_100 :
    pcp013_odBoxOk 4
      ⟨12751, 13263, 512, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_101 :
    pcp013_odBoxOk 4
      ⟨13263, 13775, 512, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_102 :
    pcp013_odBoxOk 4
      ⟨13775, 14287, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_103 :
    pcp013_odBoxOk 4
      ⟨14287, 14799, 512, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_104 :
    pcp013_odBoxOk 4
      ⟨14799, 15311, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_105 :
    pcp013_odBoxOk 4
      ⟨15311, 15823, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_106 :
    pcp013_odBoxOk 4
      ⟨15823, 16335, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_107 :
    pcp013_odBoxOk 4
      ⟨16335, 16847, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_108 :
    pcp013_odBoxOk 4
      ⟨16847, 17359, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_109 :
    pcp013_odBoxOk 4
      ⟨17359, 17871, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_110 :
    pcp013_odBoxOk 4
      ⟨17871, 18383, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_111 :
    pcp013_odBoxOk 4
      ⟨18383, 18895, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_112 :
    pcp013_odBoxOk 4
      ⟨18895, 19407, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_113 :
    pcp013_odBoxOk 4
      ⟨19407, 19919, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_114 :
    pcp013_odBoxOk 4
      ⟨19919, 20431, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_115 :
    pcp013_odBoxOk 4
      ⟨20431, 20943, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_116 :
    pcp013_odBoxOk 4
      ⟨20943, 21967, 512, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_117 :
    pcp013_odBoxOk 4
      ⟨21967, 22991, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_118 :
    pcp013_odBoxOk 4
      ⟨45982, 47567, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od4_s1_119 :
    pcp013_odBoxOk 4
      ⟨47567, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp013_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3200, 3201, 512, 48, 12, 1, false⟩, ⟨3201, 3203, 512, 48, 11, 1, false⟩,
   ⟨3203, 3207, 512, 42, 11, 1, false⟩, ⟨3207, 3215, 512, 42, 11, 1, false⟩,
   ⟨3215, 3231, 512, 42, 14, 1, false⟩, ⟨3231, 3247, 512, 42, 11, 1, false⟩,
   ⟨3247, 3263, 512, 42, 11, 1, false⟩, ⟨3263, 3279, 512, 42, 10, 1, false⟩,
   ⟨3279, 3295, 512, 42, 9, 1, false⟩, ⟨3295, 3311, 512, 42, 9, 1, false⟩,
   ⟨3311, 3343, 512, 42, 13, 1, false⟩, ⟨3343, 3375, 512, 42, 10, 1, false⟩,
   ⟨3375, 3407, 512, 42, 9, 1, false⟩, ⟨3407, 3439, 512, 42, 9, 1, false⟩,
   ⟨3439, 3471, 512, 42, 9, 1, false⟩, ⟨3471, 3503, 512, 42, 9, 1, false⟩,
   ⟨3503, 3535, 512, 42, 9, 1, false⟩, ⟨3535, 3567, 512, 42, 8, 1, false⟩,
   ⟨3567, 3599, 512, 42, 8, 1, false⟩, ⟨3599, 3631, 512, 41, 7, 1, false⟩,
   ⟨3631, 3663, 512, 41, 7, 1, false⟩, ⟨3663, 3695, 512, 41, 7, 1, false⟩,
   ⟨3695, 3727, 512, 41, 7, 1, false⟩, ⟨3727, 3759, 512, 41, 7, 1, false⟩,
   ⟨3759, 3791, 512, 41, 7, 1, false⟩, ⟨3791, 3855, 512, 41, 11, 1, false⟩,
   ⟨3855, 3919, 512, 41, 9, 1, false⟩, ⟨3919, 3983, 512, 41, 9, 1, false⟩,
   ⟨3983, 4047, 512, 41, 9, 1, false⟩, ⟨4047, 4111, 512, 41, 9, 1, false⟩,
   ⟨4111, 4175, 512, 40, 8, 1, false⟩, ⟨4175, 4239, 512, 40, 8, 1, false⟩,
   ⟨4239, 4303, 512, 40, 8, 1, false⟩, ⟨4303, 4367, 512, 40, 8, 1, false⟩,
   ⟨4367, 4431, 512, 40, 7, 1, false⟩, ⟨4431, 4495, 512, 40, 7, 1, false⟩,
   ⟨4495, 4559, 512, 40, 7, 1, false⟩, ⟨4559, 4623, 512, 40, 7, 1, false⟩,
   ⟨4623, 4687, 512, 39, 7, 1, false⟩, ⟨4687, 4751, 512, 39, 7, 1, false⟩,
   ⟨4751, 4815, 512, 39, 7, 1, false⟩, ⟨4815, 4879, 512, 39, 7, 1, false⟩,
   ⟨4879, 4943, 512, 39, 7, 1, false⟩, ⟨4943, 5007, 512, 39, 7, 1, false⟩,
   ⟨5007, 5071, 512, 39, 7, 1, false⟩, ⟨5071, 5135, 512, 39, 7, 1, false⟩,
   ⟨5135, 5199, 512, 38, 7, 1, false⟩, ⟨5199, 5263, 512, 38, 7, 1, false⟩,
   ⟨5263, 5327, 512, 38, 7, 1, false⟩, ⟨5327, 5391, 512, 38, 7, 1, false⟩,
   ⟨5391, 5455, 512, 38, 7, 1, false⟩, ⟨5455, 5519, 512, 38, 7, 1, false⟩,
   ⟨5519, 5583, 512, 38, 7, 1, false⟩, ⟨5583, 5647, 512, 38, 7, 1, false⟩,
   ⟨5647, 5711, 512, 37, 7, 1, false⟩, ⟨5711, 5775, 512, 37, 7, 1, false⟩,
   ⟨5775, 5839, 512, 37, 7, 1, false⟩, ⟨5839, 5903, 512, 37, 7, 1, false⟩,
   ⟨5903, 5967, 512, 37, 6, 1, false⟩, ⟨5967, 6031, 512, 37, 6, 1, false⟩]
def pcp013_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨6031, 6095, 512, 37, 6, 1, false⟩, ⟨6095, 6159, 512, 37, 5, 1, false⟩,
   ⟨6159, 6223, 512, 36, 5, 1, false⟩, ⟨6223, 6287, 512, 36, 5, 1, false⟩,
   ⟨6287, 6351, 512, 36, 5, 1, false⟩, ⟨6351, 6415, 512, 36, 5, 1, false⟩,
   ⟨6415, 6479, 512, 36, 5, 1, false⟩, ⟨6479, 6607, 512, 36, 8, 1, false⟩,
   ⟨6607, 6735, 512, 36, 7, 1, false⟩, ⟨6735, 6863, 512, 35, 7, 1, false⟩,
   ⟨6863, 6991, 512, 35, 6, 1, false⟩, ⟨6991, 7119, 512, 35, 6, 1, false⟩,
   ⟨7119, 7247, 512, 35, 5, 1, false⟩, ⟨7247, 7375, 512, 34, 5, 1, false⟩,
   ⟨7375, 7503, 512, 34, 5, 1, false⟩, ⟨7503, 7631, 512, 34, 5, 1, false⟩,
   ⟨7631, 7759, 512, 34, 5, 1, false⟩, ⟨7759, 7887, 512, 33, 5, 1, false⟩,
   ⟨7887, 8015, 512, 33, 5, 1, false⟩, ⟨8015, 8143, 512, 33, 5, 1, false⟩,
   ⟨8143, 8271, 512, 33, 5, 1, false⟩, ⟨8271, 8399, 512, 32, 5, 1, false⟩,
   ⟨8399, 8527, 512, 32, 5, 1, false⟩, ⟨8527, 8655, 512, 32, 5, 1, false⟩,
   ⟨8655, 8911, 512, 32, 7, 1, false⟩, ⟨8911, 9167, 512, 31, 6, 1, false⟩,
   ⟨9167, 9423, 512, 31, 5, 1, false⟩, ⟨9423, 9679, 512, 30, 5, 1, false⟩,
   ⟨9679, 9935, 512, 30, 5, 1, false⟩, ⟨9935, 10191, 512, 29, 5, 1, false⟩,
   ⟨10191, 10447, 512, 29, 5, 1, false⟩, ⟨10447, 10703, 512, 28, 5, 1, false⟩,
   ⟨10703, 10959, 512, 28, 5, 1, false⟩, ⟨10959, 11215, 512, 27, 5, 1, false⟩,
   ⟨11215, 11471, 512, 27, 5, 1, false⟩, ⟨11471, 11727, 512, 26, 4, 1, false⟩,
   ⟨11727, 11983, 512, 26, 4, 1, false⟩, ⟨11983, 12239, 512, 25, 4, 1, false⟩,
   ⟨12239, 12495, 512, 25, 7, 0, false⟩, ⟨12495, 12751, 512, 24, 5, 0, false⟩,
   ⟨12751, 13263, 512, 24, 7, 1, false⟩, ⟨13263, 13775, 512, 23, 5, 1, false⟩,
   ⟨13775, 14287, 512, 22, 5, 1, false⟩, ⟨14287, 14799, 512, 21, 5, 1, false⟩,
   ⟨14799, 15311, 512, 20, 6, 0, false⟩, ⟨15311, 15823, 512, 19, 5, 0, false⟩,
   ⟨15823, 16335, 512, 18, 5, 0, false⟩, ⟨16335, 16847, 512, 17, 5, 0, false⟩,
   ⟨16847, 17359, 512, 16, 5, 0, false⟩, ⟨17359, 17871, 512, 15, 5, 0, false⟩,
   ⟨17871, 18383, 512, 14, 5, 0, false⟩, ⟨18383, 18895, 512, 13, 4, 0, false⟩,
   ⟨18895, 19407, 512, 12, 4, 0, false⟩, ⟨19407, 19919, 512, 11, 4, 0, false⟩,
   ⟨19919, 20431, 512, 10, 4, 0, false⟩, ⟨20431, 20943, 512, 9, 4, 0, false⟩,
   ⟨20943, 21967, 512, 8, 6, 1, false⟩, ⟨21967, 22991, 512, 6, 5, 0, false⟩,
   ⟨45982, 47567, 1024, 4, 3, 0, false⟩, ⟨47567, 49152, 1024, 2, 2, 0, false⟩]
def pcp013_od4_s1_boxes : List OddFastBox :=
  pcp013_od4_s1_boxes_c0 ++ pcp013_od4_s1_boxes_c1
private theorem pcp013_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 4 48 1 49152 1024
      6031 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 4 48 1 49152 1024
      3200 512 (pcp013_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_59 <|
  hr
private theorem pcp013_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 4 48 1 49152 1024
      6031 512 pcp013_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od4_s1_119 <|
  checkOddSegFast_nil (by decide)
theorem pcp013_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 4 48 1 49152 1024
      3200 512 pcp013_od4_s1_boxes = true :=
  pcp013_od4_s1_ok_s0 <|
  pcp013_od4_s1_ok_last

theorem pcp013_od4_s1 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 4
        3200 512 49152 1024) :=
  pcp013_oddSeg 4 3200 512 (by decide) 49152 1024 (by decide)
    pcp013_od4_s1_boxes rfl pcp013_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
