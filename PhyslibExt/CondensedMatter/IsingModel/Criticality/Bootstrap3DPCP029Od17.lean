/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 17 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od27_s0_0 :
    pcp029_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_1 :
    pcp029_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_2 :
    pcp029_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_3 :
    pcp029_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_4 :
    pcp029_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_5 :
    pcp029_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_6 :
    pcp029_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_7 :
    pcp029_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_8 :
    pcp029_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_9 :
    pcp029_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_10 :
    pcp029_odBoxOk 27
      ⟨131, 135, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_11 :
    pcp029_odBoxOk 27
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_12 :
    pcp029_odBoxOk 27
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_13 :
    pcp029_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_14 :
    pcp029_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_15 :
    pcp029_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_16 :
    pcp029_odBoxOk 27
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_17 :
    pcp029_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_18 :
    pcp029_odBoxOk 27
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_19 :
    pcp029_odBoxOk 27
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_20 :
    pcp029_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_21 :
    pcp029_odBoxOk 27
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_22 :
    pcp029_odBoxOk 27
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od27_s0_23 :
    pcp029_odBoxOk 27
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 1, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩,
   ⟨129, 131, 4, 16, 6, 1, false⟩, ⟨131, 135, 4, 16, 8, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 6, 1, false⟩, ⟨147, 151, 4, 12, 6, 1, false⟩,
   ⟨151, 155, 4, 11, 6, 1, false⟩, ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 187, 4, 4, 4, 1, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 27 48 1 192 4 56 2 pcp029_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od27_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od27_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 27
        56 2 192 4) :=
  pcp029_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp029_od27_s0_boxes rfl pcp029_od27_s0_ok

theorem pcp029_od28_s0_0 :
    pcp029_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_1 :
    pcp029_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_2 :
    pcp029_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_3 :
    pcp029_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_4 :
    pcp029_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_5 :
    pcp029_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_6 :
    pcp029_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_7 :
    pcp029_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_8 :
    pcp029_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_9 :
    pcp029_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_10 :
    pcp029_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_11 :
    pcp029_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_12 :
    pcp029_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_13 :
    pcp029_odBoxOk 28
      ⟨40, 42, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_14 :
    pcp029_odBoxOk 28
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_15 :
    pcp029_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od28_s0_16 :
    pcp029_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 8, 1, false⟩, ⟨60, 61, 2, 18, 6, 1, false⟩,
   ⟨61, 62, 2, 18, 5, 1, false⟩, ⟨31, 32, 1, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 6, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 7, 1, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp029_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 28 48 1 48 1 58 2 pcp029_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od28_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od28_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 28
        58 2 48 1) :=
  pcp029_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp029_od28_s0_boxes rfl pcp029_od28_s0_ok

theorem pcp029_od29_s0_0 :
    pcp029_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_1 :
    pcp029_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_2 :
    pcp029_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_3 :
    pcp029_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_4 :
    pcp029_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_5 :
    pcp029_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_6 :
    pcp029_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_7 :
    pcp029_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_8 :
    pcp029_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_9 :
    pcp029_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_10 :
    pcp029_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_11 :
    pcp029_odBoxOk 29
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_12 :
    pcp029_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_13 :
    pcp029_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_14 :
    pcp029_odBoxOk 29
      ⟨159, 163, 4, 9, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_15 :
    pcp029_odBoxOk 29
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_16 :
    pcp029_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_17 :
    pcp029_odBoxOk 29
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_18 :
    pcp029_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_19 :
    pcp029_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_20 :
    pcp029_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od29_s0_21 :
    pcp029_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 1, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 7, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 133, 4, 16, 6, 1, false⟩, ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 6, 1, false⟩, ⟨155, 159, 4, 10, 6, 1, false⟩, ⟨159, 163, 4, 9, 9, 0, false⟩,
   ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 29 48 1 192 4 60 2 pcp029_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od29_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od29_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 29
        60 2 192 4) :=
  pcp029_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp029_od29_s0_boxes rfl pcp029_od29_s0_ok

theorem pcp029_od30_s0_0 :
    pcp029_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_1 :
    pcp029_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_2 :
    pcp029_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_3 :
    pcp029_odBoxOk 30
      ⟨65, 67, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_4 :
    pcp029_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_5 :
    pcp029_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_6 :
    pcp029_odBoxOk 30
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_7 :
    pcp029_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_8 :
    pcp029_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_9 :
    pcp029_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_10 :
    pcp029_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_11 :
    pcp029_odBoxOk 30
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_12 :
    pcp029_odBoxOk 30
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_13 :
    pcp029_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od30_s0_14 :
    pcp029_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨64, 65, 2, 16, 6, 1, false⟩,
   ⟨65, 67, 2, 16, 8, 1, false⟩, ⟨67, 69, 2, 15, 6, 1, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 85, 2, 8, 7, 1, false⟩,
   ⟨85, 89, 2, 6, 6, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 30 48 1 192 4 62 2 pcp029_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od30_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od30_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 30
        62 2 192 4) :=
  pcp029_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp029_od30_s0_boxes rfl pcp029_od30_s0_ok

theorem pcp029_od31_s0_0 :
    pcp029_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_1 :
    pcp029_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_2 :
    pcp029_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_3 :
    pcp029_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_4 :
    pcp029_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_5 :
    pcp029_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_6 :
    pcp029_odBoxOk 31
      ⟨139, 143, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_7 :
    pcp029_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_8 :
    pcp029_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_9 :
    pcp029_odBoxOk 31
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_10 :
    pcp029_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_11 :
    pcp029_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_12 :
    pcp029_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_13 :
    pcp029_odBoxOk 31
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_14 :
    pcp029_odBoxOk 31
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_15 :
    pcp029_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_16 :
    pcp029_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_17 :
    pcp029_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od31_s0_18 :
    pcp029_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 1, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 7, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 6, 1, false⟩, ⟨137, 139, 4, 14, 6, 1, false⟩,
   ⟨139, 143, 4, 14, 8, 1, false⟩, ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 6, 1, false⟩, ⟨159, 163, 4, 9, 6, 1, false⟩,
   ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 31 48 1 192 4 64 2 pcp029_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od31_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od31_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 31
        64 2 192 4) :=
  pcp029_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp029_od31_s0_boxes rfl pcp029_od31_s0_ok

theorem pcp029_od32_s0_0 :
    pcp029_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_1 :
    pcp029_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_2 :
    pcp029_odBoxOk 32
      ⟨68, 69, 2, 14, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_3 :
    pcp029_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_4 :
    pcp029_odBoxOk 32
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_5 :
    pcp029_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_6 :
    pcp029_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_7 :
    pcp029_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_8 :
    pcp029_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_9 :
    pcp029_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_10 :
    pcp029_odBoxOk 32
      ⟨83, 87, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_11 :
    pcp029_odBoxOk 32
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_12 :
    pcp029_odBoxOk 32
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od32_s0_13 :
    pcp029_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨68, 69, 2, 14, 5, 1, false⟩,
   ⟨69, 71, 2, 14, 7, 1, false⟩, ⟨71, 73, 2, 13, 7, 0, false⟩, ⟨73, 75, 2, 12, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 87, 2, 7, 7, 1, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 32 48 1 192 4 66 2 pcp029_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od32_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 32
        66 2 192 4) :=
  pcp029_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp029_od32_s0_boxes rfl pcp029_od32_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
