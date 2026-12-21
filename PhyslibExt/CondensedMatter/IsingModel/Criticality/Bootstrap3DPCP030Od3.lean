/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP030Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[703/500,176/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp030_od3_s0_0 :
    pcp030_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_1 :
    pcp030_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_2 :
    pcp030_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_3 :
    pcp030_odBoxOk 3
      ⟨66, 67, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_4 :
    pcp030_odBoxOk 3
      ⟨67, 68, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_5 :
    pcp030_odBoxOk 3
      ⟨68, 69, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_6 :
    pcp030_odBoxOk 3
      ⟨69, 70, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_7 :
    pcp030_odBoxOk 3
      ⟨70, 71, 16, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_8 :
    pcp030_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_9 :
    pcp030_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_10 :
    pcp030_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_11 :
    pcp030_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_12 :
    pcp030_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_13 :
    pcp030_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_14 :
    pcp030_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_15 :
    pcp030_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_16 :
    pcp030_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_17 :
    pcp030_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_18 :
    pcp030_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_19 :
    pcp030_odBoxOk 3
      ⟨1179, 1180, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s0_20 :
    pcp030_odBoxOk 3
      ⟨4720, 4721, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
def pcp030_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 4, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨65, 66, 16, 44, 13, 1, true⟩, ⟨66, 67, 16, 44, 12, 1, true⟩, ⟨67, 68, 16, 44, 12, 1, true⟩,
   ⟨68, 69, 16, 44, 12, 1, true⟩, ⟨69, 70, 16, 44, 12, 1, true⟩, ⟨70, 71, 16, 44, 14, 4, true⟩,
   ⟨142, 143, 32, 44, 11, 1, true⟩, ⟨143, 144, 32, 44, 12, 1, true⟩,
   ⟨288, 289, 64, 44, 12, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨586, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 588, 128, 44, 13, 1, false⟩, ⟨588, 589, 128, 44, 14, 1, false⟩,
   ⟨1178, 1179, 256, 50, 14, 1, false⟩, ⟨1179, 1180, 256, 50, 16, 1, false⟩,
   ⟨4720, 4721, 1024, 50, 17, 2, false⟩]
theorem pcp030_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 3 48 1 4721 1024 128 32 pcp030_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od3_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 3
        128 32 4721 1024) :=
  pcp030_oddSeg 3 128 32 (by decide) 4721 1024 (by decide)
    pcp030_od3_s0_boxes rfl pcp030_od3_s0_ok

theorem pcp030_od3_s1_0 :
    pcp030_odBoxOk 3
      ⟨4849, 4851, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_1 :
    pcp030_odBoxOk 3
      ⟨4851, 4855, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_2 :
    pcp030_odBoxOk 3
      ⟨4855, 4863, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_3 :
    pcp030_odBoxOk 3
      ⟨4863, 4879, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_4 :
    pcp030_odBoxOk 3
      ⟨4879, 4895, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_5 :
    pcp030_odBoxOk 3
      ⟨4895, 4911, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_6 :
    pcp030_odBoxOk 3
      ⟨4911, 4943, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_7 :
    pcp030_odBoxOk 3
      ⟨4943, 4975, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_8 :
    pcp030_odBoxOk 3
      ⟨4975, 5007, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_9 :
    pcp030_odBoxOk 3
      ⟨5007, 5039, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_10 :
    pcp030_odBoxOk 3
      ⟨5039, 5071, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_11 :
    pcp030_odBoxOk 3
      ⟨5071, 5135, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_12 :
    pcp030_odBoxOk 3
      ⟨5135, 5199, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_13 :
    pcp030_odBoxOk 3
      ⟨5199, 5263, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_14 :
    pcp030_odBoxOk 3
      ⟨5263, 5327, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_15 :
    pcp030_odBoxOk 3
      ⟨5327, 5391, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_16 :
    pcp030_odBoxOk 3
      ⟨5391, 5455, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_17 :
    pcp030_odBoxOk 3
      ⟨5455, 5583, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_18 :
    pcp030_odBoxOk 3
      ⟨5583, 5711, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_19 :
    pcp030_odBoxOk 3
      ⟨5711, 5839, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_20 :
    pcp030_odBoxOk 3
      ⟨5839, 5967, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_21 :
    pcp030_odBoxOk 3
      ⟨5967, 6095, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_22 :
    pcp030_odBoxOk 3
      ⟨6095, 6223, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_23 :
    pcp030_odBoxOk 3
      ⟨6223, 6351, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_24 :
    pcp030_odBoxOk 3
      ⟨6351, 6479, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_25 :
    pcp030_odBoxOk 3
      ⟨6479, 6607, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_26 :
    pcp030_odBoxOk 3
      ⟨6607, 6735, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_27 :
    pcp030_odBoxOk 3
      ⟨6735, 6991, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_28 :
    pcp030_odBoxOk 3
      ⟨6991, 7247, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_29 :
    pcp030_odBoxOk 3
      ⟨7247, 7503, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_30 :
    pcp030_odBoxOk 3
      ⟨7503, 7759, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_31 :
    pcp030_odBoxOk 3
      ⟨7759, 8015, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_32 :
    pcp030_odBoxOk 3
      ⟨8015, 8271, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_33 :
    pcp030_odBoxOk 3
      ⟨8271, 8527, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_34 :
    pcp030_odBoxOk 3
      ⟨8527, 8783, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_35 :
    pcp030_odBoxOk 3
      ⟨8783, 9039, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_36 :
    pcp030_odBoxOk 3
      ⟨9039, 9295, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_37 :
    pcp030_odBoxOk 3
      ⟨9295, 9551, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_38 :
    pcp030_odBoxOk 3
      ⟨9551, 9807, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_39 :
    pcp030_odBoxOk 3
      ⟨9807, 10063, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_40 :
    pcp030_odBoxOk 3
      ⟨10063, 10575, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_41 :
    pcp030_odBoxOk 3
      ⟨10575, 11087, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_42 :
    pcp030_odBoxOk 3
      ⟨11087, 11599, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_43 :
    pcp030_odBoxOk 3
      ⟨11599, 12111, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_44 :
    pcp030_odBoxOk 3
      ⟨12111, 12623, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_45 :
    pcp030_odBoxOk 3
      ⟨12623, 13135, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_46 :
    pcp030_odBoxOk 3
      ⟨13135, 13647, 1024, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_47 :
    pcp030_odBoxOk 3
      ⟨13647, 14159, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_48 :
    pcp030_odBoxOk 3
      ⟨14159, 14671, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_49 :
    pcp030_odBoxOk 3
      ⟨14671, 15183, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_50 :
    pcp030_odBoxOk 3
      ⟨15183, 15695, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_51 :
    pcp030_odBoxOk 3
      ⟨15695, 16719, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_52 :
    pcp030_odBoxOk 3
      ⟨16719, 17743, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_53 :
    pcp030_odBoxOk 3
      ⟨17743, 18767, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_54 :
    pcp030_odBoxOk 3
      ⟨18767, 19791, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_55 :
    pcp030_odBoxOk 3
      ⟨19791, 20815, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_56 :
    pcp030_odBoxOk 3
      ⟨20815, 21839, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_57 :
    pcp030_odBoxOk 3
      ⟨21839, 22863, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_58 :
    pcp030_odBoxOk 3
      ⟨22863, 23887, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_59 :
    pcp030_odBoxOk 3
      ⟨23887, 24911, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_60 :
    pcp030_odBoxOk 3
      ⟨24911, 25935, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_61 :
    pcp030_odBoxOk 3
      ⟨25935, 27983, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_62 :
    pcp030_odBoxOk 3
      ⟨27983, 30031, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_63 :
    pcp030_odBoxOk 3
      ⟨30031, 32079, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_64 :
    pcp030_odBoxOk 3
      ⟨32079, 34127, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_65 :
    pcp030_odBoxOk 3
      ⟨34127, 36175, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_66 :
    pcp030_odBoxOk 3
      ⟨36175, 38223, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_67 :
    pcp030_odBoxOk 3
      ⟨38223, 40271, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_68 :
    pcp030_odBoxOk 3
      ⟨40271, 42319, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_69 :
    pcp030_odBoxOk 3
      ⟨42319, 44367, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_70 :
    pcp030_odBoxOk 3
      ⟨44367, 48463, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od3_s1_71 :
    pcp030_odBoxOk 3
      ⟨48463, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp030_od3_s1_boxes : List OddFastBox :=
  [⟨4849, 4851, 1024, 50, 13, 1, false⟩, ⟨4851, 4855, 1024, 50, 13, 1, false⟩,
   ⟨4855, 4863, 1024, 44, 13, 1, false⟩, ⟨4863, 4879, 1024, 44, 13, 1, false⟩,
   ⟨4879, 4895, 1024, 44, 12, 1, false⟩, ⟨4895, 4911, 1024, 44, 12, 1, false⟩,
   ⟨4911, 4943, 1024, 44, 13, 1, false⟩, ⟨4943, 4975, 1024, 44, 12, 1, false⟩,
   ⟨4975, 5007, 1024, 44, 11, 1, false⟩, ⟨5007, 5039, 1024, 44, 11, 1, false⟩,
   ⟨5039, 5071, 1024, 44, 10, 1, false⟩, ⟨5071, 5135, 1024, 44, 12, 1, false⟩,
   ⟨5135, 5199, 1024, 43, 11, 1, false⟩, ⟨5199, 5263, 1024, 43, 10, 1, false⟩,
   ⟨5263, 5327, 1024, 43, 10, 1, false⟩, ⟨5327, 5391, 1024, 43, 9, 1, false⟩,
   ⟨5391, 5455, 1024, 43, 9, 1, false⟩, ⟨5455, 5583, 1024, 43, 11, 1, false⟩,
   ⟨5583, 5711, 1024, 43, 10, 1, false⟩, ⟨5711, 5839, 1024, 43, 9, 1, false⟩,
   ⟨5839, 5967, 1024, 43, 9, 1, false⟩, ⟨5967, 6095, 1024, 43, 8, 1, false⟩,
   ⟨6095, 6223, 1024, 43, 8, 1, false⟩, ⟨6223, 6351, 1024, 42, 8, 1, false⟩,
   ⟨6351, 6479, 1024, 42, 8, 1, false⟩, ⟨6479, 6607, 1024, 42, 7, 1, false⟩,
   ⟨6607, 6735, 1024, 42, 7, 1, false⟩, ⟨6735, 6991, 1024, 42, 10, 1, false⟩,
   ⟨6991, 7247, 1024, 42, 9, 1, false⟩, ⟨7247, 7503, 1024, 41, 8, 1, false⟩,
   ⟨7503, 7759, 1024, 41, 8, 1, false⟩, ⟨7759, 8015, 1024, 41, 7, 1, false⟩,
   ⟨8015, 8271, 1024, 41, 7, 1, false⟩, ⟨8271, 8527, 1024, 40, 7, 1, false⟩,
   ⟨8527, 8783, 1024, 40, 6, 1, false⟩, ⟨8783, 9039, 1024, 40, 6, 1, false⟩,
   ⟨9039, 9295, 1024, 40, 6, 1, false⟩, ⟨9295, 9551, 1024, 39, 6, 1, false⟩,
   ⟨9551, 9807, 1024, 39, 6, 1, false⟩, ⟨9807, 10063, 1024, 39, 5, 1, false⟩,
   ⟨10063, 10575, 1024, 39, 8, 1, false⟩, ⟨10575, 11087, 1024, 38, 7, 1, false⟩,
   ⟨11087, 11599, 1024, 38, 6, 1, false⟩, ⟨11599, 12111, 1024, 37, 6, 1, false⟩,
   ⟨12111, 12623, 1024, 37, 6, 1, false⟩, ⟨12623, 13135, 1024, 36, 6, 0, false⟩,
   ⟨13135, 13647, 1024, 36, 6, 0, false⟩, ⟨13647, 14159, 1024, 35, 5, 0, false⟩,
   ⟨14159, 14671, 1024, 35, 5, 0, false⟩, ⟨14671, 15183, 1024, 34, 5, 0, false⟩,
   ⟨15183, 15695, 1024, 34, 5, 0, false⟩, ⟨15695, 16719, 1024, 33, 7, 1, false⟩,
   ⟨16719, 17743, 1024, 32, 6, 0, false⟩, ⟨17743, 18767, 1024, 31, 5, 0, false⟩,
   ⟨18767, 19791, 1024, 30, 5, 0, false⟩, ⟨19791, 20815, 1024, 29, 5, 0, false⟩,
   ⟨20815, 21839, 1024, 28, 4, 0, false⟩, ⟨21839, 22863, 1024, 27, 4, 0, false⟩,
   ⟨22863, 23887, 1024, 26, 4, 0, false⟩, ⟨23887, 24911, 1024, 25, 4, 0, false⟩,
   ⟨24911, 25935, 1024, 24, 4, 0, false⟩, ⟨25935, 27983, 1024, 23, 6, 0, false⟩,
   ⟨27983, 30031, 1024, 21, 5, 0, false⟩, ⟨30031, 32079, 1024, 19, 5, 0, false⟩,
   ⟨32079, 34127, 1024, 17, 5, 0, false⟩, ⟨34127, 36175, 1024, 15, 4, 0, false⟩,
   ⟨36175, 38223, 1024, 13, 4, 0, false⟩, ⟨38223, 40271, 1024, 11, 4, 0, false⟩,
   ⟨40271, 42319, 1024, 9, 4, 0, false⟩, ⟨42319, 44367, 1024, 7, 4, 0, false⟩,
   ⟨44367, 48463, 1024, 5, 5, 0, false⟩, ⟨48463, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp030_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 3 48 1 49152 1024 4849 1024 pcp030_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od3_s1_71 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od3_s1 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 3
        4849 1024 49152 1024) :=
  pcp030_oddSeg 3 4849 1024 (by decide) 49152 1024 (by decide)
    pcp030_od3_s1_boxes rfl pcp030_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
