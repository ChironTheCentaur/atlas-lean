/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_od26_s0_0 :
    pcp016_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_1 :
    pcp016_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_2 :
    pcp016_odBoxOk 26
      ⟨56, 57, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_3 :
    pcp016_odBoxOk 26
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_4 :
    pcp016_odBoxOk 26
      ⟨29, 30, 1, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_5 :
    pcp016_odBoxOk 26
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_6 :
    pcp016_odBoxOk 26
      ⟨31, 32, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_7 :
    pcp016_odBoxOk 26
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_8 :
    pcp016_odBoxOk 26
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_9 :
    pcp016_odBoxOk 26
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_10 :
    pcp016_odBoxOk 26
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_11 :
    pcp016_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_12 :
    pcp016_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_13 :
    pcp016_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_14 :
    pcp016_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_15 :
    pcp016_odBoxOk 26
      ⟨40, 42, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_16 :
    pcp016_odBoxOk 26
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_17 :
    pcp016_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od26_s0_18 :
    pcp016_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 8, 3, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 7, 0, false⟩,
   ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 9, 1, false⟩, ⟨30, 31, 1, 18, 7, 1, false⟩,
   ⟨31, 32, 1, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 7, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 8, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp016_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 26 48 1 48 1 54 2 pcp016_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od26_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od26_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 26
        54 2 48 1) :=
  pcp016_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp016_od26_s0_boxes rfl pcp016_od26_s0_ok

theorem pcp016_od27_s0_0 :
    pcp016_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_1 :
    pcp016_odBoxOk 27
      ⟨57, 58, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_2 :
    pcp016_odBoxOk 27
      ⟨58, 59, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_3 :
    pcp016_odBoxOk 27
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_4 :
    pcp016_odBoxOk 27
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_5 :
    pcp016_odBoxOk 27
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_6 :
    pcp016_odBoxOk 27
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_7 :
    pcp016_odBoxOk 27
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_8 :
    pcp016_odBoxOk 27
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_9 :
    pcp016_odBoxOk 27
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_10 :
    pcp016_odBoxOk 27
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_11 :
    pcp016_odBoxOk 27
      ⟨67, 69, 2, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_12 :
    pcp016_odBoxOk 27
      ⟨69, 71, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_13 :
    pcp016_odBoxOk 27
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_14 :
    pcp016_odBoxOk 27
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_15 :
    pcp016_odBoxOk 27
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_16 :
    pcp016_odBoxOk 27
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_17 :
    pcp016_odBoxOk 27
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_18 :
    pcp016_odBoxOk 27
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_19 :
    pcp016_odBoxOk 27
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_20 :
    pcp016_odBoxOk 27
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_21 :
    pcp016_odBoxOk 27
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_22 :
    pcp016_odBoxOk 27
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_23 :
    pcp016_odBoxOk 27
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od27_s0_24 :
    pcp016_odBoxOk 27
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 3, true⟩, ⟨57, 58, 2, 20, 8, 1, false⟩, ⟨58, 59, 2, 19, 8, 0, false⟩,
   ⟨59, 60, 2, 19, 7, 0, false⟩, ⟨60, 61, 2, 18, 7, 0, false⟩, ⟨61, 62, 2, 18, 6, 0, false⟩,
   ⟨62, 63, 2, 17, 6, 0, false⟩, ⟨63, 64, 2, 17, 6, 0, false⟩, ⟨64, 65, 2, 16, 6, 0, false⟩,
   ⟨65, 66, 2, 16, 6, 0, false⟩, ⟨66, 67, 2, 15, 6, 0, false⟩, ⟨67, 69, 2, 15, 8, 1, false⟩,
   ⟨69, 71, 2, 14, 7, 1, false⟩, ⟨71, 73, 2, 13, 7, 0, false⟩, ⟨73, 75, 2, 12, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 6, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp016_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 27 48 1 96 2 56 2 pcp016_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od27_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od27_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 27
        56 2 96 2) :=
  pcp016_oddSeg 27 56 2 (by decide) 96 2 (by decide)
    pcp016_od27_s0_boxes rfl pcp016_od27_s0_ok

theorem pcp016_od28_s0_0 :
    pcp016_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_1 :
    pcp016_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_2 :
    pcp016_odBoxOk 28
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_3 :
    pcp016_odBoxOk 28
      ⟨61, 63, 2, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_4 :
    pcp016_odBoxOk 28
      ⟨63, 65, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_5 :
    pcp016_odBoxOk 28
      ⟨65, 67, 2, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_6 :
    pcp016_odBoxOk 28
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_7 :
    pcp016_odBoxOk 28
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_8 :
    pcp016_odBoxOk 28
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_9 :
    pcp016_odBoxOk 28
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_10 :
    pcp016_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_11 :
    pcp016_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_12 :
    pcp016_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_13 :
    pcp016_odBoxOk 28
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_14 :
    pcp016_odBoxOk 28
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_15 :
    pcp016_odBoxOk 28
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od28_s0_16 :
    pcp016_odBoxOk 28
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 8, 3, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 7, 0, false⟩,
   ⟨61, 63, 2, 18, 9, 1, false⟩, ⟨63, 65, 2, 17, 7, 1, false⟩, ⟨65, 67, 2, 16, 8, 0, false⟩,
   ⟨67, 69, 2, 15, 7, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩, ⟨71, 73, 2, 13, 6, 0, false⟩,
   ⟨73, 75, 2, 12, 6, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 85, 2, 8, 7, 1, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp016_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 28 48 1 192 4 58 2 pcp016_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od28_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od28_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 28
        58 2 192 4) :=
  pcp016_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp016_od28_s0_boxes rfl pcp016_od28_s0_ok

theorem pcp016_od29_s0_0 :
    pcp016_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_1 :
    pcp016_odBoxOk 29
      ⟨61, 62, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_2 :
    pcp016_odBoxOk 29
      ⟨62, 63, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_3 :
    pcp016_odBoxOk 29
      ⟨63, 64, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_4 :
    pcp016_odBoxOk 29
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_5 :
    pcp016_odBoxOk 29
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_6 :
    pcp016_odBoxOk 29
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_7 :
    pcp016_odBoxOk 29
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_8 :
    pcp016_odBoxOk 29
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_9 :
    pcp016_odBoxOk 29
      ⟨69, 71, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_10 :
    pcp016_odBoxOk 29
      ⟨71, 73, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_11 :
    pcp016_odBoxOk 29
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_12 :
    pcp016_odBoxOk 29
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_13 :
    pcp016_odBoxOk 29
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_14 :
    pcp016_odBoxOk 29
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_15 :
    pcp016_odBoxOk 29
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_16 :
    pcp016_odBoxOk 29
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_17 :
    pcp016_odBoxOk 29
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_18 :
    pcp016_odBoxOk 29
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_19 :
    pcp016_odBoxOk 29
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_20 :
    pcp016_odBoxOk 29
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od29_s0_21 :
    pcp016_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 3, true⟩, ⟨61, 62, 2, 18, 8, 1, false⟩, ⟨62, 63, 2, 17, 7, 0, false⟩,
   ⟨63, 64, 2, 17, 6, 0, false⟩, ⟨64, 65, 2, 16, 6, 0, false⟩, ⟨65, 66, 2, 16, 6, 0, false⟩,
   ⟨66, 67, 2, 15, 6, 0, false⟩, ⟨67, 68, 2, 15, 6, 0, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 8, 1, false⟩, ⟨71, 73, 2, 13, 7, 1, false⟩, ⟨73, 75, 2, 12, 7, 0, false⟩,
   ⟨75, 77, 2, 11, 7, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩,
   ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp016_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 29 48 1 96 2 60 2 pcp016_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od29_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od29_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 29
        60 2 96 2) :=
  pcp016_oddSeg 29 60 2 (by decide) 96 2 (by decide)
    pcp016_od29_s0_boxes rfl pcp016_od29_s0_ok

theorem pcp016_od30_s0_0 :
    pcp016_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_1 :
    pcp016_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_2 :
    pcp016_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_3 :
    pcp016_odBoxOk 30
      ⟨65, 67, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_4 :
    pcp016_odBoxOk 30
      ⟨67, 69, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_5 :
    pcp016_odBoxOk 30
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_6 :
    pcp016_odBoxOk 30
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_7 :
    pcp016_odBoxOk 30
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_8 :
    pcp016_odBoxOk 30
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_9 :
    pcp016_odBoxOk 30
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_10 :
    pcp016_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_11 :
    pcp016_odBoxOk 30
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_12 :
    pcp016_odBoxOk 30
      ⟨83, 87, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_13 :
    pcp016_odBoxOk 30
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_14 :
    pcp016_odBoxOk 30
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od30_s0_15 :
    pcp016_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 3, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨64, 65, 2, 16, 6, 0, false⟩,
   ⟨65, 67, 2, 16, 8, 1, false⟩, ⟨67, 69, 2, 15, 7, 1, false⟩, ⟨69, 71, 2, 14, 7, 0, false⟩,
   ⟨71, 73, 2, 13, 7, 0, false⟩, ⟨73, 75, 2, 12, 6, 0, false⟩, ⟨75, 77, 2, 11, 6, 0, false⟩,
   ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 7, 1, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp016_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 30 48 1 192 4 62 2 pcp016_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od30_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od30_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 30
        62 2 192 4) :=
  pcp016_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp016_od30_s0_boxes rfl pcp016_od30_s0_ok

theorem pcp016_od31_s0_0 :
    pcp016_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_1 :
    pcp016_odBoxOk 31
      ⟨65, 66, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_2 :
    pcp016_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_3 :
    pcp016_odBoxOk 31
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_4 :
    pcp016_odBoxOk 31
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_5 :
    pcp016_odBoxOk 31
      ⟨69, 70, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_6 :
    pcp016_odBoxOk 31
      ⟨35, 36, 1, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_7 :
    pcp016_odBoxOk 31
      ⟨36, 37, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_8 :
    pcp016_odBoxOk 31
      ⟨37, 38, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_9 :
    pcp016_odBoxOk 31
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_10 :
    pcp016_odBoxOk 31
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_11 :
    pcp016_odBoxOk 31
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_12 :
    pcp016_odBoxOk 31
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_13 :
    pcp016_odBoxOk 31
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_14 :
    pcp016_odBoxOk 31
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_15 :
    pcp016_odBoxOk 31
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_16 :
    pcp016_odBoxOk 31
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_17 :
    pcp016_odBoxOk 31
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od31_s0_18 :
    pcp016_odBoxOk 31
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp016_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 0, true⟩, ⟨65, 66, 2, 16, 7, 1, false⟩, ⟨66, 67, 2, 15, 6, 0, false⟩,
   ⟨67, 68, 2, 15, 6, 0, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩, ⟨69, 70, 2, 14, 6, 0, false⟩,
   ⟨35, 36, 1, 13, 9, 1, false⟩, ⟨36, 37, 1, 12, 8, 1, false⟩, ⟨37, 38, 1, 11, 7, 1, false⟩,
   ⟨38, 39, 1, 10, 7, 0, false⟩, ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp016_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 31 48 1 48 1 64 2 pcp016_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od31_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od31_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 31
        64 2 48 1) :=
  pcp016_oddSeg 31 64 2 (by decide) 48 1 (by decide)
    pcp016_od31_s0_boxes rfl pcp016_od31_s0_ok

theorem pcp016_od32_s0_0 :
    pcp016_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_1 :
    pcp016_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_2 :
    pcp016_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_3 :
    pcp016_odBoxOk 32
      ⟨69, 71, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_4 :
    pcp016_odBoxOk 32
      ⟨71, 73, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_5 :
    pcp016_odBoxOk 32
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_6 :
    pcp016_odBoxOk 32
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_7 :
    pcp016_odBoxOk 32
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_8 :
    pcp016_odBoxOk 32
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_9 :
    pcp016_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_10 :
    pcp016_odBoxOk 32
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_11 :
    pcp016_odBoxOk 32
      ⟨85, 89, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_12 :
    pcp016_odBoxOk 32
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od32_s0_13 :
    pcp016_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 0, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 7, 1, false⟩, ⟨71, 73, 2, 13, 8, 0, false⟩, ⟨73, 75, 2, 12, 7, 0, false⟩,
   ⟨75, 77, 2, 11, 6, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 89, 2, 6, 6, 1, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp016_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 32 48 1 192 4 66 2 pcp016_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od32_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 32
        66 2 192 4) :=
  pcp016_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp016_od32_s0_boxes rfl pcp016_od32_s0_ok

theorem pcp016_od33_s0_0 :
    pcp016_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_1 :
    pcp016_odBoxOk 33
      ⟨69, 70, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_2 :
    pcp016_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_3 :
    pcp016_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_4 :
    pcp016_odBoxOk 33
      ⟨73, 75, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_5 :
    pcp016_odBoxOk 33
      ⟨75, 77, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_6 :
    pcp016_odBoxOk 33
      ⟨77, 79, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_7 :
    pcp016_odBoxOk 33
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_8 :
    pcp016_odBoxOk 33
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_9 :
    pcp016_odBoxOk 33
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_10 :
    pcp016_odBoxOk 33
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_11 :
    pcp016_odBoxOk 33
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_12 :
    pcp016_odBoxOk 33
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_13 :
    pcp016_odBoxOk 33
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od33_s0_14 :
    pcp016_odBoxOk 33
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 0, true⟩, ⟨69, 70, 2, 14, 7, 1, false⟩, ⟨70, 71, 2, 13, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 8, 1, false⟩, ⟨73, 75, 2, 12, 7, 1, false⟩, ⟨75, 77, 2, 11, 7, 1, false⟩,
   ⟨77, 79, 2, 10, 7, 1, false⟩, ⟨79, 81, 2, 9, 7, 0, false⟩, ⟨81, 83, 2, 8, 7, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp016_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 33 48 1 96 2 68 2 pcp016_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od33_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od33_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 33
        68 2 96 2) :=
  pcp016_oddSeg 33 68 2 (by decide) 96 2 (by decide)
    pcp016_od33_s0_boxes rfl pcp016_od33_s0_ok

theorem pcp016_od34_s0_0 :
    pcp016_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_1 :
    pcp016_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_2 :
    pcp016_odBoxOk 34
      ⟨36, 37, 1, 12, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_3 :
    pcp016_odBoxOk 34
      ⟨37, 38, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_4 :
    pcp016_odBoxOk 34
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_5 :
    pcp016_odBoxOk 34
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_6 :
    pcp016_odBoxOk 34
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_7 :
    pcp016_odBoxOk 34
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_8 :
    pcp016_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_9 :
    pcp016_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_10 :
    pcp016_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od34_s0_11 :
    pcp016_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 0, true⟩, ⟨71, 72, 2, 13, 7, 1, false⟩, ⟨36, 37, 1, 12, 10, 1, false⟩,
   ⟨37, 38, 1, 11, 8, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 1, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp016_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 34 48 1 48 1 70 2 pcp016_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od34_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od34_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 34
        70 2 48 1) :=
  pcp016_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp016_od34_s0_boxes rfl pcp016_od34_s0_ok

theorem pcp016_od35_s0_0 :
    pcp016_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_1 :
    pcp016_odBoxOk 35
      ⟨73, 74, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_2 :
    pcp016_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_3 :
    pcp016_odBoxOk 35
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_4 :
    pcp016_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_5 :
    pcp016_odBoxOk 35
      ⟨79, 81, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_6 :
    pcp016_odBoxOk 35
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_7 :
    pcp016_odBoxOk 35
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_8 :
    pcp016_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_9 :
    pcp016_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_10 :
    pcp016_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_11 :
    pcp016_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od35_s0_12 :
    pcp016_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp016_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 7, 0, true⟩, ⟨73, 74, 2, 12, 7, 1, false⟩, ⟨74, 75, 2, 11, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 8, 1, false⟩, ⟨77, 79, 2, 10, 7, 1, false⟩, ⟨79, 81, 2, 9, 7, 1, false⟩,
   ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 7, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 1, false⟩]
theorem pcp016_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 35 48 1 96 2 72 2 pcp016_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od35_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od35_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 35
        72 2 96 2) :=
  pcp016_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp016_od35_s0_boxes rfl pcp016_od35_s0_ok

theorem pcp016_od36_s0_0 :
    pcp016_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_1 :
    pcp016_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_2 :
    pcp016_odBoxOk 36
      ⟨38, 39, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_3 :
    pcp016_odBoxOk 36
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_4 :
    pcp016_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_5 :
    pcp016_odBoxOk 36
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_6 :
    pcp016_odBoxOk 36
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_7 :
    pcp016_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_8 :
    pcp016_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_9 :
    pcp016_odBoxOk 36
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od36_s0_10 :
    pcp016_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp016_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 7, 1, false⟩, ⟨38, 39, 1, 10, 9, 1, false⟩,
   ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 6, 0, false⟩,
   ⟨42, 43, 1, 6, 6, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp016_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 36 48 1 48 1 74 2 pcp016_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od36_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od36_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 36
        74 2 48 1) :=
  pcp016_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp016_od36_s0_boxes rfl pcp016_od36_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
