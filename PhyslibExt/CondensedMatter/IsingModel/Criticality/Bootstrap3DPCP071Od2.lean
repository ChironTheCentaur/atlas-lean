/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP071Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[2583/2000,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp071_od2_s0_0 :
    pcp071_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_1 :
    pcp071_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_2 :
    pcp071_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_3 :
    pcp071_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_4 :
    pcp071_odBoxOk 2
      ⟨104, 105, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_5 :
    pcp071_odBoxOk 2
      ⟨105, 106, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_6 :
    pcp071_odBoxOk 2
      ⟨212, 213, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_7 :
    pcp071_odBoxOk 2
      ⟨426, 427, 128, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp071_od2_s0_8 :
    pcp071_odBoxOk 2
      ⟨427, 428, 128, 45, 17, 4, true⟩ = true := by
  decide +kernel
def pcp071_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 12, 4, true⟩, ⟨104, 105, 32, 45, 12, 1, true⟩,
   ⟨105, 106, 32, 45, 13, 1, true⟩, ⟨212, 213, 64, 45, 14, 1, true⟩,
   ⟨426, 427, 128, 45, 15, 1, true⟩, ⟨427, 428, 128, 45, 17, 4, true⟩]
theorem pcp071_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 2 48 1 428 128 48 16 pcp071_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp071_od2_s0 :
    OnRect 5170 5184 12915 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 2
        48 16 428 128) :=
  pcp071_oddSeg 2 48 16 (by decide) 428 128 (by decide)
    pcp071_od2_s0_boxes rfl pcp071_od2_s0_ok

theorem pcp071_od2_s1_0 :
    pcp071_odBoxOk 2
      ⟨476, 477, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_1 :
    pcp071_odBoxOk 2
      ⟨477, 479, 128, 45, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_2 :
    pcp071_odBoxOk 2
      ⟨479, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_3 :
    pcp071_odBoxOk 2
      ⟨481, 483, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_4 :
    pcp071_odBoxOk 2
      ⟨483, 485, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_5 :
    pcp071_odBoxOk 2
      ⟨485, 487, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_6 :
    pcp071_odBoxOk 2
      ⟨487, 491, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_7 :
    pcp071_odBoxOk 2
      ⟨491, 495, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_8 :
    pcp071_odBoxOk 2
      ⟨495, 499, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_9 :
    pcp071_odBoxOk 2
      ⟨499, 503, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_10 :
    pcp071_odBoxOk 2
      ⟨503, 507, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_11 :
    pcp071_odBoxOk 2
      ⟨507, 511, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_12 :
    pcp071_odBoxOk 2
      ⟨511, 515, 128, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_13 :
    pcp071_odBoxOk 2
      ⟨515, 519, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_14 :
    pcp071_odBoxOk 2
      ⟨519, 523, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_15 :
    pcp071_odBoxOk 2
      ⟨523, 527, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_16 :
    pcp071_odBoxOk 2
      ⟨527, 531, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_17 :
    pcp071_odBoxOk 2
      ⟨531, 535, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_18 :
    pcp071_odBoxOk 2
      ⟨535, 539, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_19 :
    pcp071_odBoxOk 2
      ⟨539, 543, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_20 :
    pcp071_odBoxOk 2
      ⟨543, 547, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_21 :
    pcp071_odBoxOk 2
      ⟨547, 551, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_22 :
    pcp071_odBoxOk 2
      ⟨551, 555, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_23 :
    pcp071_odBoxOk 2
      ⟨555, 557, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_24 :
    pcp071_odBoxOk 2
      ⟨557, 559, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_25 :
    pcp071_odBoxOk 2
      ⟨559, 561, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_26 :
    pcp071_odBoxOk 2
      ⟨561, 563, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_27 :
    pcp071_odBoxOk 2
      ⟨563, 565, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_28 :
    pcp071_odBoxOk 2
      ⟨565, 567, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_29 :
    pcp071_odBoxOk 2
      ⟨567, 568, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_30 :
    pcp071_odBoxOk 2
      ⟨568, 569, 128, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_31 :
    pcp071_odBoxOk 2
      ⟨2276, 2277, 512, 50, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s1_32 :
    pcp071_odBoxOk 2
      ⟨4554, 4555, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
def pcp071_od2_s1_boxes : List OddFastBox :=
  [⟨476, 477, 128, 45, 15, 1, false⟩, ⟨477, 479, 128, 45, 15, 2, false⟩,
   ⟨479, 481, 128, 45, 14, 1, false⟩, ⟨481, 483, 128, 45, 13, 1, false⟩,
   ⟨483, 485, 128, 45, 13, 1, false⟩, ⟨485, 487, 128, 45, 13, 1, false⟩,
   ⟨487, 491, 128, 45, 17, 1, false⟩, ⟨491, 495, 128, 45, 13, 1, false⟩,
   ⟨495, 499, 128, 45, 13, 1, false⟩, ⟨499, 503, 128, 45, 13, 1, false⟩,
   ⟨503, 507, 128, 45, 12, 1, false⟩, ⟨507, 511, 128, 45, 12, 1, false⟩,
   ⟨511, 515, 128, 45, 12, 1, false⟩, ⟨515, 519, 128, 44, 12, 1, false⟩,
   ⟨519, 523, 128, 44, 12, 1, false⟩, ⟨523, 527, 128, 44, 12, 1, false⟩,
   ⟨527, 531, 128, 44, 12, 1, false⟩, ⟨531, 535, 128, 44, 12, 1, false⟩,
   ⟨535, 539, 128, 44, 12, 1, false⟩, ⟨539, 543, 128, 44, 12, 1, false⟩,
   ⟨543, 547, 128, 44, 13, 1, false⟩, ⟨547, 551, 128, 44, 13, 1, false⟩,
   ⟨551, 555, 128, 44, 14, 1, false⟩, ⟨555, 557, 128, 44, 12, 1, false⟩,
   ⟨557, 559, 128, 44, 13, 1, false⟩, ⟨559, 561, 128, 44, 13, 1, false⟩,
   ⟨561, 563, 128, 44, 13, 1, false⟩, ⟨563, 565, 128, 44, 14, 1, false⟩,
   ⟨565, 567, 128, 44, 15, 1, false⟩, ⟨567, 568, 128, 44, 15, 1, false⟩,
   ⟨568, 569, 128, 44, 16, 2, false⟩, ⟨2276, 2277, 512, 50, 16, 2, false⟩,
   ⟨4554, 4555, 1024, 50, 17, 2, false⟩]
theorem pcp071_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 2 48 1 4555 1024 476 128 pcp071_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s1_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp071_od2_s1 :
    OnRect 5170 5184 12915 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 2
        476 128 4555 1024) :=
  pcp071_oddSeg 2 476 128 (by decide) 4555 1024 (by decide)
    pcp071_od2_s1_boxes rfl pcp071_od2_s1_ok

theorem pcp071_od2_s2_0 :
    pcp071_odBoxOk 2
      ⟨4859, 4861, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_1 :
    pcp071_odBoxOk 2
      ⟨4861, 4865, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_2 :
    pcp071_odBoxOk 2
      ⟨4865, 4873, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_3 :
    pcp071_odBoxOk 2
      ⟨4873, 4889, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_4 :
    pcp071_odBoxOk 2
      ⟨4889, 4905, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_5 :
    pcp071_odBoxOk 2
      ⟨4905, 4937, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_6 :
    pcp071_odBoxOk 2
      ⟨4937, 4969, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_7 :
    pcp071_odBoxOk 2
      ⟨4969, 5001, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_8 :
    pcp071_odBoxOk 2
      ⟨5001, 5033, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_9 :
    pcp071_odBoxOk 2
      ⟨5033, 5065, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_10 :
    pcp071_odBoxOk 2
      ⟨5065, 5097, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_11 :
    pcp071_odBoxOk 2
      ⟨5097, 5161, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_12 :
    pcp071_odBoxOk 2
      ⟨5161, 5225, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_13 :
    pcp071_odBoxOk 2
      ⟨5225, 5289, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_14 :
    pcp071_odBoxOk 2
      ⟨5289, 5353, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_15 :
    pcp071_odBoxOk 2
      ⟨5353, 5417, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_16 :
    pcp071_odBoxOk 2
      ⟨5417, 5481, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_17 :
    pcp071_odBoxOk 2
      ⟨5481, 5545, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_18 :
    pcp071_odBoxOk 2
      ⟨5545, 5609, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_19 :
    pcp071_odBoxOk 2
      ⟨5609, 5737, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_20 :
    pcp071_odBoxOk 2
      ⟨5737, 5865, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_21 :
    pcp071_odBoxOk 2
      ⟨5865, 5993, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_22 :
    pcp071_odBoxOk 2
      ⟨5993, 6121, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_23 :
    pcp071_odBoxOk 2
      ⟨6121, 6249, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_24 :
    pcp071_odBoxOk 2
      ⟨6249, 6377, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_25 :
    pcp071_odBoxOk 2
      ⟨6377, 6505, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_26 :
    pcp071_odBoxOk 2
      ⟨6505, 6633, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_27 :
    pcp071_odBoxOk 2
      ⟨6633, 6761, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_28 :
    pcp071_odBoxOk 2
      ⟨6761, 6889, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_29 :
    pcp071_odBoxOk 2
      ⟨6889, 7145, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_30 :
    pcp071_odBoxOk 2
      ⟨7145, 7401, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_31 :
    pcp071_odBoxOk 2
      ⟨7401, 7657, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_32 :
    pcp071_odBoxOk 2
      ⟨7657, 7913, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_33 :
    pcp071_odBoxOk 2
      ⟨7913, 8169, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_34 :
    pcp071_odBoxOk 2
      ⟨8169, 8425, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_35 :
    pcp071_odBoxOk 2
      ⟨8425, 8681, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_36 :
    pcp071_odBoxOk 2
      ⟨8681, 8937, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_37 :
    pcp071_odBoxOk 2
      ⟨8937, 9193, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_38 :
    pcp071_odBoxOk 2
      ⟨9193, 9449, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_39 :
    pcp071_odBoxOk 2
      ⟨9449, 9705, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_40 :
    pcp071_odBoxOk 2
      ⟨9705, 9961, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_41 :
    pcp071_odBoxOk 2
      ⟨9961, 10473, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_42 :
    pcp071_odBoxOk 2
      ⟨10473, 10985, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_43 :
    pcp071_odBoxOk 2
      ⟨10985, 11497, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_44 :
    pcp071_odBoxOk 2
      ⟨11497, 12009, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_45 :
    pcp071_odBoxOk 2
      ⟨12009, 12521, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_46 :
    pcp071_odBoxOk 2
      ⟨12521, 13033, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_47 :
    pcp071_odBoxOk 2
      ⟨13033, 13545, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_48 :
    pcp071_odBoxOk 2
      ⟨13545, 14057, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_49 :
    pcp071_odBoxOk 2
      ⟨14057, 14569, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_50 :
    pcp071_odBoxOk 2
      ⟨14569, 15081, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_51 :
    pcp071_odBoxOk 2
      ⟨15081, 15593, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_52 :
    pcp071_odBoxOk 2
      ⟨15593, 16617, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_53 :
    pcp071_odBoxOk 2
      ⟨16617, 17641, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_54 :
    pcp071_odBoxOk 2
      ⟨17641, 18665, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_55 :
    pcp071_odBoxOk 2
      ⟨18665, 19689, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_56 :
    pcp071_odBoxOk 2
      ⟨19689, 20713, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_57 :
    pcp071_odBoxOk 2
      ⟨20713, 21737, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_58 :
    pcp071_odBoxOk 2
      ⟨21737, 22761, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_59 :
    pcp071_odBoxOk 2
      ⟨22761, 23785, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_60 :
    pcp071_odBoxOk 2
      ⟨23785, 25833, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_61 :
    pcp071_odBoxOk 2
      ⟨25833, 27881, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_62 :
    pcp071_odBoxOk 2
      ⟨27881, 29929, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_63 :
    pcp071_odBoxOk 2
      ⟨29929, 31977, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_64 :
    pcp071_odBoxOk 2
      ⟨31977, 34025, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_65 :
    pcp071_odBoxOk 2
      ⟨34025, 36073, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_66 :
    pcp071_odBoxOk 2
      ⟨36073, 38121, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_67 :
    pcp071_odBoxOk 2
      ⟨38121, 40169, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_68 :
    pcp071_odBoxOk 2
      ⟨40169, 44265, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_69 :
    pcp071_odBoxOk 2
      ⟨44265, 48361, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp071_od2_s2_70 :
    pcp071_odBoxOk 2
      ⟨48361, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp071_od2_s2_boxes : List OddFastBox :=
  [⟨4859, 4861, 1024, 50, 13, 1, false⟩, ⟨4861, 4865, 1024, 50, 13, 1, false⟩,
   ⟨4865, 4873, 1024, 44, 13, 1, false⟩, ⟨4873, 4889, 1024, 44, 13, 1, false⟩,
   ⟨4889, 4905, 1024, 44, 13, 1, false⟩, ⟨4905, 4937, 1024, 44, 15, 1, false⟩,
   ⟨4937, 4969, 1024, 44, 13, 1, false⟩, ⟨4969, 5001, 1024, 44, 12, 1, false⟩,
   ⟨5001, 5033, 1024, 44, 11, 1, false⟩, ⟨5033, 5065, 1024, 44, 11, 1, false⟩,
   ⟨5065, 5097, 1024, 44, 11, 1, false⟩, ⟨5097, 5161, 1024, 44, 13, 1, false⟩,
   ⟨5161, 5225, 1024, 43, 11, 1, false⟩, ⟨5225, 5289, 1024, 43, 11, 1, false⟩,
   ⟨5289, 5353, 1024, 43, 10, 1, false⟩, ⟨5353, 5417, 1024, 43, 9, 1, false⟩,
   ⟨5417, 5481, 1024, 43, 9, 1, false⟩, ⟨5481, 5545, 1024, 43, 9, 1, false⟩,
   ⟨5545, 5609, 1024, 43, 9, 1, false⟩, ⟨5609, 5737, 1024, 43, 11, 1, false⟩,
   ⟨5737, 5865, 1024, 43, 10, 1, false⟩, ⟨5865, 5993, 1024, 43, 9, 1, false⟩,
   ⟨5993, 6121, 1024, 43, 9, 1, false⟩, ⟨6121, 6249, 1024, 43, 8, 1, false⟩,
   ⟨6249, 6377, 1024, 42, 8, 1, false⟩, ⟨6377, 6505, 1024, 42, 7, 1, false⟩,
   ⟨6505, 6633, 1024, 42, 7, 1, false⟩, ⟨6633, 6761, 1024, 42, 7, 1, false⟩,
   ⟨6761, 6889, 1024, 42, 7, 1, false⟩, ⟨6889, 7145, 1024, 42, 9, 1, false⟩,
   ⟨7145, 7401, 1024, 42, 8, 1, false⟩, ⟨7401, 7657, 1024, 41, 7, 1, false⟩,
   ⟨7657, 7913, 1024, 41, 7, 1, false⟩, ⟨7913, 8169, 1024, 41, 7, 1, false⟩,
   ⟨8169, 8425, 1024, 41, 7, 1, false⟩, ⟨8425, 8681, 1024, 40, 6, 1, false⟩,
   ⟨8681, 8937, 1024, 40, 6, 1, false⟩, ⟨8937, 9193, 1024, 40, 6, 1, false⟩,
   ⟨9193, 9449, 1024, 40, 6, 1, false⟩, ⟨9449, 9705, 1024, 39, 6, 1, false⟩,
   ⟨9705, 9961, 1024, 39, 5, 1, false⟩, ⟨9961, 10473, 1024, 39, 8, 1, false⟩,
   ⟨10473, 10985, 1024, 38, 7, 1, false⟩, ⟨10985, 11497, 1024, 38, 7, 1, false⟩,
   ⟨11497, 12009, 1024, 37, 6, 1, false⟩, ⟨12009, 12521, 1024, 37, 6, 1, false⟩,
   ⟨12521, 13033, 1024, 36, 6, 1, false⟩, ⟨13033, 13545, 1024, 36, 5, 1, false⟩,
   ⟨13545, 14057, 1024, 35, 5, 1, false⟩, ⟨14057, 14569, 1024, 35, 5, 1, false⟩,
   ⟨14569, 15081, 1024, 34, 5, 1, false⟩, ⟨15081, 15593, 1024, 34, 5, 1, false⟩,
   ⟨15593, 16617, 1024, 33, 7, 1, false⟩, ⟨16617, 17641, 1024, 32, 6, 1, false⟩,
   ⟨17641, 18665, 1024, 31, 5, 1, false⟩, ⟨18665, 19689, 1024, 30, 6, 0, false⟩,
   ⟨19689, 20713, 1024, 29, 5, 0, false⟩, ⟨20713, 21737, 1024, 28, 5, 0, false⟩,
   ⟨21737, 22761, 1024, 27, 5, 0, false⟩, ⟨22761, 23785, 1024, 26, 4, 0, false⟩,
   ⟨23785, 25833, 1024, 25, 7, 1, false⟩, ⟨25833, 27881, 1024, 23, 6, 0, false⟩,
   ⟨27881, 29929, 1024, 21, 5, 0, false⟩, ⟨29929, 31977, 1024, 19, 5, 0, false⟩,
   ⟨31977, 34025, 1024, 17, 5, 0, false⟩, ⟨34025, 36073, 1024, 15, 4, 0, false⟩,
   ⟨36073, 38121, 1024, 13, 4, 0, false⟩, ⟨38121, 40169, 1024, 11, 4, 0, false⟩,
   ⟨40169, 44265, 1024, 9, 6, 0, false⟩, ⟨44265, 48361, 1024, 5, 5, 0, false⟩,
   ⟨48361, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp071_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp071_pPos pcp071_pNeg pcp071_pPosCol pcp071_pNegCol
      5170 5184 12915 12975 10000 2 48 1 49152 1024 4859 1024 pcp071_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp071_od2_s2_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp071_od2_s2 :
    OnRect 5170 5184 12915 12975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp071_alpha 48 1 2
        4859 1024 49152 1024) :=
  pcp071_oddSeg 2 4859 1024 (by decide) 49152 1024 (by decide)
    pcp071_od2_s2_boxes rfl pcp071_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
