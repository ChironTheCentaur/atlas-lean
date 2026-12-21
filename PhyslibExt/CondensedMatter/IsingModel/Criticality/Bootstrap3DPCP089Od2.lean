/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 2 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od2_s0_0 :
    pcp089_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od2_s0_1 :
    pcp089_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od2_s0_2 :
    pcp089_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od2_s0_3 :
    pcp089_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od2_s0_4 :
    pcp089_odBoxOk 2
      ⟨408, 409, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od2_s0_5 :
    pcp089_odBoxOk 2
      ⟨1636, 1637, 512, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp089_od2_s0_6 :
    pcp089_odBoxOk 2
      ⟨3274, 3275, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp089_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 13, 4, true⟩, ⟨408, 409, 128, 45, 13, 4, true⟩,
   ⟨1636, 1637, 512, 51, 14, 4, true⟩, ⟨3274, 3275, 1024, 51, 15, 4, true⟩]
theorem pcp089_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 2 48 1 3275 1024 48 16 pcp089_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od2_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 2
        48 16 3275 1024) :=
  pcp089_oddSeg 2 48 16 (by decide) 3275 1024 (by decide)
    pcp089_od2_s0_boxes rfl pcp089_od2_s0_ok

theorem pcp089_od2_s1_0 :
    pcp089_odBoxOk 2
      ⟨3931, 3933, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_1 :
    pcp089_odBoxOk 2
      ⟨3933, 3937, 1024, 51, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_2 :
    pcp089_odBoxOk 2
      ⟨3937, 3945, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_3 :
    pcp089_odBoxOk 2
      ⟨3945, 3961, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_4 :
    pcp089_odBoxOk 2
      ⟨3961, 3977, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_5 :
    pcp089_odBoxOk 2
      ⟨3977, 3993, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_6 :
    pcp089_odBoxOk 2
      ⟨3993, 4025, 1024, 45, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_7 :
    pcp089_odBoxOk 2
      ⟨4025, 4057, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_8 :
    pcp089_odBoxOk 2
      ⟨4057, 4089, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_9 :
    pcp089_odBoxOk 2
      ⟨4089, 4121, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_10 :
    pcp089_odBoxOk 2
      ⟨4121, 4153, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_11 :
    pcp089_odBoxOk 2
      ⟨4153, 4185, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_12 :
    pcp089_odBoxOk 2
      ⟨4185, 4217, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_13 :
    pcp089_odBoxOk 2
      ⟨4217, 4249, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_14 :
    pcp089_odBoxOk 2
      ⟨4249, 4281, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_15 :
    pcp089_odBoxOk 2
      ⟨4281, 4313, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_16 :
    pcp089_odBoxOk 2
      ⟨4313, 4345, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_17 :
    pcp089_odBoxOk 2
      ⟨4345, 4377, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_18 :
    pcp089_odBoxOk 2
      ⟨4377, 4409, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_19 :
    pcp089_odBoxOk 2
      ⟨4409, 4425, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_20 :
    pcp089_odBoxOk 2
      ⟨4425, 4441, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_21 :
    pcp089_odBoxOk 2
      ⟨4441, 4457, 1024, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_22 :
    pcp089_odBoxOk 2
      ⟨4457, 4461, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_23 :
    pcp089_odBoxOk 2
      ⟨4461, 4465, 1024, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s1_24 :
    pcp089_odBoxOk 2
      ⟨4465, 4466, 1024, 50, 16, 2, false⟩ = true := by
  decide +kernel
def pcp089_od2_s1_boxes : List OddFastBox :=
  [⟨3931, 3933, 1024, 51, 14, 1, false⟩, ⟨3933, 3937, 1024, 51, 14, 1, false⟩,
   ⟨3937, 3945, 1024, 45, 14, 1, false⟩, ⟨3945, 3961, 1024, 45, 14, 1, false⟩,
   ⟨3961, 3977, 1024, 45, 13, 1, false⟩, ⟨3977, 3993, 1024, 45, 13, 1, false⟩,
   ⟨3993, 4025, 1024, 45, 14, 2, false⟩, ⟨4025, 4057, 1024, 45, 14, 1, false⟩,
   ⟨4057, 4089, 1024, 45, 13, 1, false⟩, ⟨4089, 4121, 1024, 45, 13, 1, false⟩,
   ⟨4121, 4153, 1024, 44, 13, 1, false⟩, ⟨4153, 4185, 1024, 44, 12, 1, false⟩,
   ⟨4185, 4217, 1024, 44, 12, 1, false⟩, ⟨4217, 4249, 1024, 44, 12, 1, false⟩,
   ⟨4249, 4281, 1024, 44, 13, 1, false⟩, ⟨4281, 4313, 1024, 44, 13, 1, false⟩,
   ⟨4313, 4345, 1024, 44, 13, 1, false⟩, ⟨4345, 4377, 1024, 44, 13, 1, false⟩,
   ⟨4377, 4409, 1024, 44, 15, 1, false⟩, ⟨4409, 4425, 1024, 44, 13, 1, false⟩,
   ⟨4425, 4441, 1024, 44, 14, 1, false⟩, ⟨4441, 4457, 1024, 44, 16, 2, false⟩,
   ⟨4457, 4461, 1024, 50, 15, 1, false⟩, ⟨4461, 4465, 1024, 50, 16, 2, false⟩,
   ⟨4465, 4466, 1024, 50, 16, 2, false⟩]
theorem pcp089_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 2 48 1 4466 1024 3931 1024 pcp089_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s1_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od2_s1 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 2
        3931 1024 4466 1024) :=
  pcp089_oddSeg 2 3931 1024 (by decide) 4466 1024 (by decide)
    pcp089_od2_s1_boxes rfl pcp089_od2_s1_ok

theorem pcp089_od2_s2_0 :
    pcp089_odBoxOk 2
      ⟨2625, 2626, 512, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_1 :
    pcp089_odBoxOk 2
      ⟨1313, 1314, 256, 49, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_2 :
    pcp089_odBoxOk 2
      ⟨657, 658, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_3 :
    pcp089_odBoxOk 2
      ⟨329, 330, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_4 :
    pcp089_odBoxOk 2
      ⟨165, 166, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_5 :
    pcp089_odBoxOk 2
      ⟨166, 167, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_6 :
    pcp089_odBoxOk 2
      ⟨167, 169, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_7 :
    pcp089_odBoxOk 2
      ⟨169, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_8 :
    pcp089_odBoxOk 2
      ⟨171, 173, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_9 :
    pcp089_odBoxOk 2
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_10 :
    pcp089_odBoxOk 2
      ⟨175, 177, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_11 :
    pcp089_odBoxOk 2
      ⟨177, 179, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_12 :
    pcp089_odBoxOk 2
      ⟨179, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_13 :
    pcp089_odBoxOk 2
      ⟨183, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_14 :
    pcp089_odBoxOk 2
      ⟨187, 191, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_15 :
    pcp089_odBoxOk 2
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_16 :
    pcp089_odBoxOk 2
      ⟨195, 199, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_17 :
    pcp089_odBoxOk 2
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_18 :
    pcp089_odBoxOk 2
      ⟨203, 207, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_19 :
    pcp089_odBoxOk 2
      ⟨207, 215, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_20 :
    pcp089_odBoxOk 2
      ⟨215, 223, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_21 :
    pcp089_odBoxOk 2
      ⟨223, 231, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_22 :
    pcp089_odBoxOk 2
      ⟨231, 239, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_23 :
    pcp089_odBoxOk 2
      ⟨239, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_24 :
    pcp089_odBoxOk 2
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_25 :
    pcp089_odBoxOk 2
      ⟨255, 263, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_26 :
    pcp089_odBoxOk 2
      ⟨263, 271, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_27 :
    pcp089_odBoxOk 2
      ⟨271, 279, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_28 :
    pcp089_odBoxOk 2
      ⟨279, 295, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_29 :
    pcp089_odBoxOk 2
      ⟨295, 311, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_30 :
    pcp089_odBoxOk 2
      ⟨311, 327, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_31 :
    pcp089_odBoxOk 2
      ⟨327, 343, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_32 :
    pcp089_odBoxOk 2
      ⟨343, 359, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_33 :
    pcp089_odBoxOk 2
      ⟨359, 375, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_34 :
    pcp089_odBoxOk 2
      ⟨375, 391, 32, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_35 :
    pcp089_odBoxOk 2
      ⟨391, 407, 32, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_36 :
    pcp089_odBoxOk 2
      ⟨407, 439, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_37 :
    pcp089_odBoxOk 2
      ⟨439, 471, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_38 :
    pcp089_odBoxOk 2
      ⟨471, 503, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_39 :
    pcp089_odBoxOk 2
      ⟨503, 535, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_40 :
    pcp089_odBoxOk 2
      ⟨535, 567, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_41 :
    pcp089_odBoxOk 2
      ⟨567, 599, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_42 :
    pcp089_odBoxOk 2
      ⟨599, 631, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_43 :
    pcp089_odBoxOk 2
      ⟨631, 663, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_44 :
    pcp089_odBoxOk 2
      ⟨663, 727, 32, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_45 :
    pcp089_odBoxOk 2
      ⟨727, 791, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_46 :
    pcp089_odBoxOk 2
      ⟨791, 855, 32, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_47 :
    pcp089_odBoxOk 2
      ⟨855, 919, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_48 :
    pcp089_odBoxOk 2
      ⟨919, 983, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_49 :
    pcp089_odBoxOk 2
      ⟨983, 1047, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_50 :
    pcp089_odBoxOk 2
      ⟨1047, 1111, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_51 :
    pcp089_odBoxOk 2
      ⟨1111, 1239, 32, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_52 :
    pcp089_odBoxOk 2
      ⟨1239, 1367, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_53 :
    pcp089_odBoxOk 2
      ⟨1367, 1495, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od2_s2_54 :
    pcp089_odBoxOk 2
      ⟨1495, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od2_s2_boxes : List OddFastBox :=
  [⟨2625, 2626, 512, 49, 13, 1, false⟩, ⟨1313, 1314, 256, 49, 12, 1, false⟩,
   ⟨657, 658, 128, 43, 12, 1, false⟩, ⟨329, 330, 64, 43, 12, 1, false⟩,
   ⟨165, 166, 32, 43, 12, 1, false⟩, ⟨166, 167, 32, 43, 11, 1, false⟩,
   ⟨167, 169, 32, 43, 13, 1, false⟩, ⟨169, 171, 32, 43, 11, 1, false⟩,
   ⟨171, 173, 32, 43, 10, 1, false⟩, ⟨173, 175, 32, 43, 10, 1, false⟩,
   ⟨175, 177, 32, 43, 9, 1, false⟩, ⟨177, 179, 32, 43, 9, 1, false⟩,
   ⟨179, 183, 32, 43, 11, 1, false⟩, ⟨183, 187, 32, 43, 9, 1, false⟩,
   ⟨187, 191, 32, 43, 9, 1, false⟩, ⟨191, 195, 32, 43, 9, 1, false⟩,
   ⟨195, 199, 32, 42, 8, 1, false⟩, ⟨199, 203, 32, 42, 8, 1, false⟩,
   ⟨203, 207, 32, 42, 7, 1, false⟩, ⟨207, 215, 32, 42, 10, 1, false⟩,
   ⟨215, 223, 32, 42, 8, 1, false⟩, ⟨223, 231, 32, 42, 8, 1, false⟩,
   ⟨231, 239, 32, 41, 7, 1, false⟩, ⟨239, 247, 32, 41, 7, 1, false⟩,
   ⟨247, 255, 32, 41, 7, 1, false⟩, ⟨255, 263, 32, 41, 6, 1, false⟩,
   ⟨263, 271, 32, 40, 6, 1, false⟩, ⟨271, 279, 32, 40, 6, 1, false⟩,
   ⟨279, 295, 32, 40, 8, 1, false⟩, ⟨295, 311, 32, 39, 7, 1, false⟩,
   ⟨311, 327, 32, 39, 7, 1, false⟩, ⟨327, 343, 32, 38, 6, 1, false⟩,
   ⟨343, 359, 32, 38, 6, 1, false⟩, ⟨359, 375, 32, 37, 5, 1, false⟩,
   ⟨375, 391, 32, 37, 5, 1, false⟩, ⟨391, 407, 32, 36, 5, 1, false⟩,
   ⟨407, 439, 32, 36, 8, 1, false⟩, ⟨439, 471, 32, 35, 6, 1, false⟩,
   ⟨471, 503, 32, 34, 6, 1, false⟩, ⟨503, 535, 32, 33, 5, 1, false⟩,
   ⟨535, 567, 32, 32, 6, 0, false⟩, ⟨567, 599, 32, 31, 6, 0, false⟩,
   ⟨599, 631, 32, 30, 5, 0, false⟩, ⟨631, 663, 32, 29, 5, 0, false⟩,
   ⟨663, 727, 32, 28, 6, 1, false⟩, ⟨727, 791, 32, 26, 6, 0, false⟩,
   ⟨791, 855, 32, 24, 6, 0, false⟩, ⟨855, 919, 32, 22, 5, 0, false⟩,
   ⟨919, 983, 32, 20, 5, 0, false⟩, ⟨983, 1047, 32, 18, 5, 0, false⟩,
   ⟨1047, 1111, 32, 16, 4, 0, false⟩, ⟨1111, 1239, 32, 14, 7, 0, false⟩,
   ⟨1239, 1367, 32, 10, 6, 0, false⟩, ⟨1367, 1495, 32, 6, 5, 0, false⟩,
   ⟨1495, 1536, 32, 2, 2, 0, false⟩]
theorem pcp089_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 2 48 1 1536 32 2625 512 pcp089_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od2_s2_54 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od2_s2 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 2
        2625 512 1536 32) :=
  pcp089_oddSeg 2 2625 512 (by decide) 1536 32 (by decide)
    pcp089_od2_s2_boxes rfl pcp089_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
