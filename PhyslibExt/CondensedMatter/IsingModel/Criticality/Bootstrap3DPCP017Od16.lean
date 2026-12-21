/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 16 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od28_s0_0 :
    pcp017_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_1 :
    pcp017_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_2 :
    pcp017_odBoxOk 28
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_3 :
    pcp017_odBoxOk 28
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_4 :
    pcp017_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_5 :
    pcp017_odBoxOk 28
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_6 :
    pcp017_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_7 :
    pcp017_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_8 :
    pcp017_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_9 :
    pcp017_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_10 :
    pcp017_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_11 :
    pcp017_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_12 :
    pcp017_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_13 :
    pcp017_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_14 :
    pcp017_odBoxOk 28
      ⟨41, 43, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_15 :
    pcp017_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_16 :
    pcp017_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od28_s0_17 :
    pcp017_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 7, 0, false⟩,
   ⟨61, 62, 2, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 7, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 1, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp017_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 28 48 1 96 2 58 2 pcp017_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od28_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od28_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 28
        58 2 96 2) :=
  pcp017_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp017_od28_s0_boxes rfl pcp017_od28_s0_ok

theorem pcp017_od29_s0_0 :
    pcp017_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_1 :
    pcp017_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_2 :
    pcp017_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_3 :
    pcp017_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_4 :
    pcp017_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_5 :
    pcp017_odBoxOk 29
      ⟨129, 131, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_6 :
    pcp017_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_7 :
    pcp017_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_8 :
    pcp017_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_9 :
    pcp017_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_10 :
    pcp017_odBoxOk 29
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_11 :
    pcp017_odBoxOk 29
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_12 :
    pcp017_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_13 :
    pcp017_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_14 :
    pcp017_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_15 :
    pcp017_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_16 :
    pcp017_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_17 :
    pcp017_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_18 :
    pcp017_odBoxOk 29
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od29_s0_19 :
    pcp017_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 7, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 8, 0, false⟩,
   ⟨131, 135, 4, 16, 8, 1, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 8, 0, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 187, 4, 4, 4, 1, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 29 48 1 192 4 60 2 pcp017_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od29_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od29_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 29
        60 2 192 4) :=
  pcp017_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp017_od29_s0_boxes rfl pcp017_od29_s0_ok

theorem pcp017_od30_s0_0 :
    pcp017_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_1 :
    pcp017_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_2 :
    pcp017_odBoxOk 30
      ⟨64, 65, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_3 :
    pcp017_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_4 :
    pcp017_odBoxOk 30
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_5 :
    pcp017_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_6 :
    pcp017_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_7 :
    pcp017_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_8 :
    pcp017_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_9 :
    pcp017_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_10 :
    pcp017_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_11 :
    pcp017_odBoxOk 30
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_12 :
    pcp017_odBoxOk 30
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_13 :
    pcp017_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od30_s0_14 :
    pcp017_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨64, 65, 2, 16, 7, 0, false⟩,
   ⟨65, 67, 2, 16, 7, 1, false⟩, ⟨67, 69, 2, 15, 7, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 85, 2, 8, 7, 1, false⟩,
   ⟨85, 89, 2, 6, 6, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 30 48 1 192 4 62 2 pcp017_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od30_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od30_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 30
        62 2 192 4) :=
  pcp017_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp017_od30_s0_boxes rfl pcp017_od30_s0_ok

theorem pcp017_od31_s0_0 :
    pcp017_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_1 :
    pcp017_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_2 :
    pcp017_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_3 :
    pcp017_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_4 :
    pcp017_odBoxOk 31
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_5 :
    pcp017_odBoxOk 31
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_6 :
    pcp017_odBoxOk 31
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_7 :
    pcp017_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_8 :
    pcp017_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_9 :
    pcp017_odBoxOk 31
      ⟨153, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_10 :
    pcp017_odBoxOk 31
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_11 :
    pcp017_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_12 :
    pcp017_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_13 :
    pcp017_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_14 :
    pcp017_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_15 :
    pcp017_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_16 :
    pcp017_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od31_s0_17 :
    pcp017_odBoxOk 31
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 7, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 141, 4, 14, 8, 1, false⟩,
   ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩, ⟨149, 153, 4, 11, 7, 1, false⟩,
   ⟨153, 157, 4, 10, 8, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 31 48 1 192 4 64 2 pcp017_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od31_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od31_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 31
        64 2 192 4) :=
  pcp017_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp017_od31_s0_boxes rfl pcp017_od31_s0_ok

theorem pcp017_od32_s0_0 :
    pcp017_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_1 :
    pcp017_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_2 :
    pcp017_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_3 :
    pcp017_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_4 :
    pcp017_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_5 :
    pcp017_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_6 :
    pcp017_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_7 :
    pcp017_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_8 :
    pcp017_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_9 :
    pcp017_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_10 :
    pcp017_odBoxOk 32
      ⟨83, 87, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_11 :
    pcp017_odBoxOk 32
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_12 :
    pcp017_odBoxOk 32
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od32_s0_13 :
    pcp017_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 7, 1, false⟩, ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 87, 2, 7, 7, 1, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 32 48 1 192 4 66 2 pcp017_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od32_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 32
        66 2 192 4) :=
  pcp017_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp017_od32_s0_boxes rfl pcp017_od32_s0_ok

theorem pcp017_od33_s0_0 :
    pcp017_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_1 :
    pcp017_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_2 :
    pcp017_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_3 :
    pcp017_odBoxOk 33
      ⟨141, 143, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_4 :
    pcp017_odBoxOk 33
      ⟨143, 147, 4, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_5 :
    pcp017_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_6 :
    pcp017_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_7 :
    pcp017_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_8 :
    pcp017_odBoxOk 33
      ⟨159, 163, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_9 :
    pcp017_odBoxOk 33
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_10 :
    pcp017_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_11 :
    pcp017_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_12 :
    pcp017_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_13 :
    pcp017_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_14 :
    pcp017_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od33_s0_15 :
    pcp017_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨138, 139, 4, 14, 5, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 8, 0, false⟩, ⟨143, 147, 4, 13, 9, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩, ⟨159, 163, 4, 9, 8, 0, false⟩,
   ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 33 48 1 192 4 68 2 pcp017_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od33_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 33
        68 2 192 4) :=
  pcp017_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp017_od33_s0_boxes rfl pcp017_od33_s0_ok

theorem pcp017_od34_s0_0 :
    pcp017_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_1 :
    pcp017_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_2 :
    pcp017_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_3 :
    pcp017_odBoxOk 34
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_4 :
    pcp017_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_5 :
    pcp017_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_6 :
    pcp017_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_7 :
    pcp017_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_8 :
    pcp017_odBoxOk 34
      ⟨42, 44, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_9 :
    pcp017_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od34_s0_10 :
    pcp017_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 4, true⟩, ⟨71, 72, 2, 13, 7, 1, false⟩, ⟨36, 37, 1, 12, 9, 1, false⟩,
   ⟨37, 38, 1, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 6, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 1, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp017_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 34 48 1 48 1 70 2 pcp017_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od34_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od34_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 34
        70 2 48 1) :=
  pcp017_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp017_od34_s0_boxes rfl pcp017_od34_s0_ok

theorem pcp017_od35_s0_0 :
    pcp017_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_1 :
    pcp017_odBoxOk 35
      ⟨146, 147, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_2 :
    pcp017_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_3 :
    pcp017_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_4 :
    pcp017_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_5 :
    pcp017_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_6 :
    pcp017_odBoxOk 35
      ⟨159, 163, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_7 :
    pcp017_odBoxOk 35
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_8 :
    pcp017_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_9 :
    pcp017_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_10 :
    pcp017_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_11 :
    pcp017_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_12 :
    pcp017_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od35_s0_13 :
    pcp017_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨146, 147, 4, 12, 8, 0, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩,
   ⟨149, 151, 4, 11, 7, 0, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 8, 0, false⟩, ⟨163, 167, 4, 8, 8, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 35 48 1 192 4 72 2 pcp017_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od35_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 35
        72 2 192 4) :=
  pcp017_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp017_od35_s0_boxes rfl pcp017_od35_s0_ok

theorem pcp017_od36_s0_0 :
    pcp017_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_1 :
    pcp017_odBoxOk 36
      ⟨75, 76, 2, 11, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_2 :
    pcp017_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_3 :
    pcp017_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_4 :
    pcp017_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_5 :
    pcp017_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_6 :
    pcp017_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_7 :
    pcp017_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_8 :
    pcp017_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od36_s0_9 :
    pcp017_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 3, true⟩, ⟨75, 76, 2, 11, 10, 0, false⟩, ⟨38, 39, 1, 10, 8, 1, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp017_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 36 48 1 96 2 74 2 pcp017_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od36_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od36_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 36
        74 2 96 2) :=
  pcp017_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp017_od36_s0_boxes rfl pcp017_od36_s0_ok

theorem pcp017_od37_s0_0 :
    pcp017_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_1 :
    pcp017_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_2 :
    pcp017_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_3 :
    pcp017_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_4 :
    pcp017_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_5 :
    pcp017_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_6 :
    pcp017_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_7 :
    pcp017_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_8 :
    pcp017_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_9 :
    pcp017_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_10 :
    pcp017_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od37_s0_11 :
    pcp017_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨154, 155, 4, 10, 6, 0, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩,
   ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 8, 0, false⟩,
   ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 37 48 1 192 4 76 2 pcp017_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od37_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 37
        76 2 192 4) :=
  pcp017_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp017_od37_s0_boxes rfl pcp017_od37_s0_ok

theorem pcp017_od38_s0_0 :
    pcp017_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_1 :
    pcp017_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_2 :
    pcp017_odBoxOk 38
      ⟨40, 41, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_3 :
    pcp017_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_4 :
    pcp017_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_5 :
    pcp017_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_6 :
    pcp017_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od38_s0_7 :
    pcp017_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 3, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 8, 0, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 1, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp017_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 38 48 1 48 1 78 2 pcp017_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od38_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od38_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 38
        78 2 48 1) :=
  pcp017_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp017_od38_s0_boxes rfl pcp017_od38_s0_ok

theorem pcp017_od39_s0_0 :
    pcp017_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_1 :
    pcp017_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_2 :
    pcp017_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_3 :
    pcp017_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_4 :
    pcp017_odBoxOk 39
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_5 :
    pcp017_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_6 :
    pcp017_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_7 :
    pcp017_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_8 :
    pcp017_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od39_s0_9 :
    pcp017_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 6, 0, false⟩, ⟨163, 165, 4, 8, 6, 1, false⟩,
   ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp017_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 39 48 1 192 4 80 2 pcp017_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od39_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 39
        80 2 192 4) :=
  pcp017_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp017_od39_s0_boxes rfl pcp017_od39_s0_ok

theorem pcp017_od40_s0_0 :
    pcp017_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp017_od40_s0_1 :
    pcp017_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od40_s0_2 :
    pcp017_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od40_s0_3 :
    pcp017_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od40_s0_4 :
    pcp017_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od40_s0_5 :
    pcp017_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od40_s0_6 :
    pcp017_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 3, true⟩, ⟨83, 84, 2, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp017_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 40 48 1 48 1 82 2 pcp017_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od40_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 40
        82 2 48 1) :=
  pcp017_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp017_od40_s0_boxes rfl pcp017_od40_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
