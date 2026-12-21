/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od8_s0_0 :
    pcp045_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_1 :
    pcp045_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_2 :
    pcp045_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_3 :
    pcp045_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_4 :
    pcp045_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_5 :
    pcp045_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_6 :
    pcp045_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_7 :
    pcp045_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_8 :
    pcp045_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_9 :
    pcp045_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_10 :
    pcp045_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_11 :
    pcp045_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_12 :
    pcp045_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_13 :
    pcp045_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_14 :
    pcp045_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_15 :
    pcp045_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_16 :
    pcp045_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_17 :
    pcp045_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_18 :
    pcp045_odBoxOk 8
      ⟨647, 648, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_19 :
    pcp045_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_20 :
    pcp045_odBoxOk 8
      ⟨1297, 1298, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_21 :
    pcp045_odBoxOk 8
      ⟨1298, 1299, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s0_22 :
    pcp045_odBoxOk 8
      ⟨2598, 2599, 256, 44, 16, 2, false⟩ = true := by
  decide +kernel
def pcp045_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨158, 159, 16, 39, 11, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 10, 1, false⟩, ⟨320, 321, 32, 38, 10, 1, false⟩,
   ⟨321, 322, 32, 38, 11, 1, false⟩, ⟨644, 645, 64, 38, 10, 1, false⟩,
   ⟨645, 646, 64, 38, 11, 1, false⟩, ⟨646, 647, 64, 38, 11, 1, false⟩,
   ⟨647, 648, 64, 38, 12, 1, false⟩, ⟨1296, 1297, 128, 38, 12, 1, false⟩,
   ⟨1297, 1298, 128, 38, 12, 1, false⟩, ⟨1298, 1299, 128, 38, 14, 1, false⟩,
   ⟨2598, 2599, 256, 44, 16, 2, false⟩]
theorem pcp045_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 8 48 1 2599 256 72 8 pcp045_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od8_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 8
        72 8 2599 256) :=
  pcp045_oddSeg 8 72 8 (by decide) 2599 256 (by decide)
    pcp045_od8_s0_boxes rfl pcp045_od8_s0_ok

theorem pcp045_od8_s1_0 :
    pcp045_odBoxOk 8
      ⟨2611, 2613, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_1 :
    pcp045_odBoxOk 8
      ⟨2613, 2617, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_2 :
    pcp045_odBoxOk 8
      ⟨2617, 2621, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_3 :
    pcp045_odBoxOk 8
      ⟨2621, 2625, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_4 :
    pcp045_odBoxOk 8
      ⟨2625, 2633, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_5 :
    pcp045_odBoxOk 8
      ⟨2633, 2641, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_6 :
    pcp045_odBoxOk 8
      ⟨2641, 2649, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_7 :
    pcp045_odBoxOk 8
      ⟨2649, 2657, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_8 :
    pcp045_odBoxOk 8
      ⟨2657, 2665, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_9 :
    pcp045_odBoxOk 8
      ⟨2665, 2681, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_10 :
    pcp045_odBoxOk 8
      ⟨2681, 2697, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_11 :
    pcp045_odBoxOk 8
      ⟨2697, 2713, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_12 :
    pcp045_odBoxOk 8
      ⟨2713, 2729, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_13 :
    pcp045_odBoxOk 8
      ⟨2729, 2745, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_14 :
    pcp045_odBoxOk 8
      ⟨2745, 2761, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_15 :
    pcp045_odBoxOk 8
      ⟨2761, 2777, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_16 :
    pcp045_odBoxOk 8
      ⟨2777, 2793, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_17 :
    pcp045_odBoxOk 8
      ⟨2793, 2809, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_18 :
    pcp045_odBoxOk 8
      ⟨2809, 2841, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_19 :
    pcp045_odBoxOk 8
      ⟨2841, 2873, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_20 :
    pcp045_odBoxOk 8
      ⟨2873, 2905, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_21 :
    pcp045_odBoxOk 8
      ⟨2905, 2937, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_22 :
    pcp045_odBoxOk 8
      ⟨2937, 2969, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_23 :
    pcp045_odBoxOk 8
      ⟨2969, 3001, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_24 :
    pcp045_odBoxOk 8
      ⟨3001, 3033, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_25 :
    pcp045_odBoxOk 8
      ⟨3033, 3065, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_26 :
    pcp045_odBoxOk 8
      ⟨3065, 3097, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_27 :
    pcp045_odBoxOk 8
      ⟨3097, 3129, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_28 :
    pcp045_odBoxOk 8
      ⟨3129, 3161, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_29 :
    pcp045_odBoxOk 8
      ⟨3161, 3193, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_30 :
    pcp045_odBoxOk 8
      ⟨3193, 3225, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_31 :
    pcp045_odBoxOk 8
      ⟨3225, 3257, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_32 :
    pcp045_odBoxOk 8
      ⟨3257, 3321, 256, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_33 :
    pcp045_odBoxOk 8
      ⟨3321, 3385, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_34 :
    pcp045_odBoxOk 8
      ⟨3385, 3449, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_35 :
    pcp045_odBoxOk 8
      ⟨3449, 3513, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_36 :
    pcp045_odBoxOk 8
      ⟨3513, 3577, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_37 :
    pcp045_odBoxOk 8
      ⟨3577, 3641, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_38 :
    pcp045_odBoxOk 8
      ⟨3641, 3705, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_39 :
    pcp045_odBoxOk 8
      ⟨3705, 3769, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_40 :
    pcp045_odBoxOk 8
      ⟨3769, 3833, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_41 :
    pcp045_odBoxOk 8
      ⟨3833, 3897, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_42 :
    pcp045_odBoxOk 8
      ⟨3897, 3961, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_43 :
    pcp045_odBoxOk 8
      ⟨3961, 4025, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_44 :
    pcp045_odBoxOk 8
      ⟨4025, 4153, 256, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_45 :
    pcp045_odBoxOk 8
      ⟨4153, 4281, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_46 :
    pcp045_odBoxOk 8
      ⟨4281, 4409, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_47 :
    pcp045_odBoxOk 8
      ⟨4409, 4537, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_48 :
    pcp045_odBoxOk 8
      ⟨4537, 4665, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_49 :
    pcp045_odBoxOk 8
      ⟨4665, 4793, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_50 :
    pcp045_odBoxOk 8
      ⟨4793, 4921, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_51 :
    pcp045_odBoxOk 8
      ⟨4921, 5049, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_52 :
    pcp045_odBoxOk 8
      ⟨5049, 5177, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_53 :
    pcp045_odBoxOk 8
      ⟨5177, 5305, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_54 :
    pcp045_odBoxOk 8
      ⟨5305, 5561, 256, 28, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_55 :
    pcp045_odBoxOk 8
      ⟨5561, 5817, 256, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_56 :
    pcp045_odBoxOk 8
      ⟨5817, 6073, 256, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_57 :
    pcp045_odBoxOk 8
      ⟨6073, 6329, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_58 :
    pcp045_odBoxOk 8
      ⟨6329, 6585, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_59 :
    pcp045_odBoxOk 8
      ⟨6585, 6841, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_60 :
    pcp045_odBoxOk 8
      ⟨6841, 7097, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_61 :
    pcp045_odBoxOk 8
      ⟨7097, 7353, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_62 :
    pcp045_odBoxOk 8
      ⟨7353, 7609, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_63 :
    pcp045_odBoxOk 8
      ⟨7609, 7865, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_64 :
    pcp045_odBoxOk 8
      ⟨7865, 8121, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_65 :
    pcp045_odBoxOk 8
      ⟨8121, 8377, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_66 :
    pcp045_odBoxOk 8
      ⟨8377, 8889, 256, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_67 :
    pcp045_odBoxOk 8
      ⟨8889, 9401, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_68 :
    pcp045_odBoxOk 8
      ⟨9401, 9913, 256, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_69 :
    pcp045_odBoxOk 8
      ⟨9913, 10425, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_70 :
    pcp045_odBoxOk 8
      ⟨10425, 10937, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_71 :
    pcp045_odBoxOk 8
      ⟨10937, 11449, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_72 :
    pcp045_odBoxOk 8
      ⟨22898, 23737, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od8_s1_73 :
    pcp045_odBoxOk 8
      ⟨23737, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od8_s1_boxes : List OddFastBox :=
  [⟨2611, 2613, 256, 38, 12, 1, false⟩, ⟨2613, 2617, 256, 38, 13, 1, false⟩,
   ⟨2617, 2621, 256, 38, 11, 1, false⟩, ⟨2621, 2625, 256, 38, 11, 1, false⟩,
   ⟨2625, 2633, 256, 38, 13, 1, false⟩, ⟨2633, 2641, 256, 38, 11, 1, false⟩,
   ⟨2641, 2649, 256, 38, 10, 1, false⟩, ⟨2649, 2657, 256, 38, 9, 1, false⟩,
   ⟨2657, 2665, 256, 38, 9, 1, false⟩, ⟨2665, 2681, 256, 38, 12, 1, false⟩,
   ⟨2681, 2697, 256, 38, 10, 1, false⟩, ⟨2697, 2713, 256, 38, 9, 1, false⟩,
   ⟨2713, 2729, 256, 38, 9, 1, false⟩, ⟨2729, 2745, 256, 38, 8, 1, false⟩,
   ⟨2745, 2761, 256, 38, 8, 1, false⟩, ⟨2761, 2777, 256, 38, 8, 1, false⟩,
   ⟨2777, 2793, 256, 38, 8, 1, false⟩, ⟨2793, 2809, 256, 38, 7, 1, false⟩,
   ⟨2809, 2841, 256, 38, 10, 1, false⟩, ⟨2841, 2873, 256, 37, 9, 1, false⟩,
   ⟨2873, 2905, 256, 37, 8, 1, false⟩, ⟨2905, 2937, 256, 37, 8, 1, false⟩,
   ⟨2937, 2969, 256, 37, 8, 1, false⟩, ⟨2969, 3001, 256, 37, 7, 1, false⟩,
   ⟨3001, 3033, 256, 37, 7, 1, false⟩, ⟨3033, 3065, 256, 37, 7, 1, false⟩,
   ⟨3065, 3097, 256, 37, 7, 1, false⟩, ⟨3097, 3129, 256, 36, 7, 1, false⟩,
   ⟨3129, 3161, 256, 36, 7, 1, false⟩, ⟨3161, 3193, 256, 36, 7, 1, false⟩,
   ⟨3193, 3225, 256, 36, 6, 1, false⟩, ⟨3225, 3257, 256, 36, 6, 1, false⟩,
   ⟨3257, 3321, 256, 36, 9, 1, false⟩, ⟨3321, 3385, 256, 36, 8, 1, false⟩,
   ⟨3385, 3449, 256, 35, 7, 1, false⟩, ⟨3449, 3513, 256, 35, 7, 1, false⟩,
   ⟨3513, 3577, 256, 35, 7, 1, false⟩, ⟨3577, 3641, 256, 35, 6, 1, false⟩,
   ⟨3641, 3705, 256, 34, 6, 1, false⟩, ⟨3705, 3769, 256, 34, 6, 1, false⟩,
   ⟨3769, 3833, 256, 34, 6, 1, false⟩, ⟨3833, 3897, 256, 34, 6, 1, false⟩,
   ⟨3897, 3961, 256, 33, 5, 1, false⟩, ⟨3961, 4025, 256, 33, 5, 1, false⟩,
   ⟨4025, 4153, 256, 33, 8, 1, false⟩, ⟨4153, 4281, 256, 32, 7, 1, false⟩,
   ⟨4281, 4409, 256, 32, 6, 1, false⟩, ⟨4409, 4537, 256, 31, 6, 1, false⟩,
   ⟨4537, 4665, 256, 31, 6, 1, false⟩, ⟨4665, 4793, 256, 30, 5, 1, false⟩,
   ⟨4793, 4921, 256, 30, 5, 1, false⟩, ⟨4921, 5049, 256, 29, 5, 1, false⟩,
   ⟨5049, 5177, 256, 29, 5, 1, false⟩, ⟨5177, 5305, 256, 28, 6, 0, false⟩,
   ⟨5305, 5561, 256, 28, 9, 1, false⟩, ⟨5561, 5817, 256, 27, 6, 1, false⟩,
   ⟨5817, 6073, 256, 26, 6, 1, false⟩, ⟨6073, 6329, 256, 25, 6, 0, false⟩,
   ⟨6329, 6585, 256, 24, 5, 0, false⟩, ⟨6585, 6841, 256, 23, 5, 0, false⟩,
   ⟨6841, 7097, 256, 22, 5, 0, false⟩, ⟨7097, 7353, 256, 21, 5, 0, false⟩,
   ⟨7353, 7609, 256, 20, 5, 0, false⟩, ⟨7609, 7865, 256, 19, 5, 0, false⟩,
   ⟨7865, 8121, 256, 18, 4, 0, false⟩, ⟨8121, 8377, 256, 17, 4, 0, false⟩,
   ⟨8377, 8889, 256, 16, 8, 0, false⟩, ⟨8889, 9401, 256, 14, 6, 0, false⟩,
   ⟨9401, 9913, 256, 12, 6, 0, false⟩, ⟨9913, 10425, 256, 10, 5, 0, false⟩,
   ⟨10425, 10937, 256, 8, 5, 0, false⟩, ⟨10937, 11449, 256, 6, 5, 0, false⟩,
   ⟨22898, 23737, 512, 4, 4, 0, false⟩, ⟨23737, 24576, 512, 2, 2, 0, false⟩]
theorem pcp045_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 8 48 1 24576 512 2611 256 pcp045_od8_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od8_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od8_s1 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 8
        2611 256 24576 512) :=
  pcp045_oddSeg 8 2611 256 (by decide) 24576 512 (by decide)
    pcp045_od8_s1_boxes rfl pcp045_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
