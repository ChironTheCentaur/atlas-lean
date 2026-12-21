/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP044Core

/-!
# Parent Odd Continuum Chunk 17 for `[103/200,517/1000]x[537/400,541/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp044_od24_s0_0 :
    pcp044_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_1 :
    pcp044_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_2 :
    pcp044_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_3 :
    pcp044_odBoxOk 24
      ⟨53, 54, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_4 :
    pcp044_odBoxOk 24
      ⟨54, 55, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_5 :
    pcp044_odBoxOk 24
      ⟨55, 56, 2, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_6 :
    pcp044_odBoxOk 24
      ⟨28, 29, 1, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_7 :
    pcp044_odBoxOk 24
      ⟨29, 30, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_8 :
    pcp044_odBoxOk 24
      ⟨30, 31, 1, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_9 :
    pcp044_odBoxOk 24
      ⟨31, 32, 1, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_10 :
    pcp044_odBoxOk 24
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_11 :
    pcp044_odBoxOk 24
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_12 :
    pcp044_odBoxOk 24
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_13 :
    pcp044_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_14 :
    pcp044_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_15 :
    pcp044_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_16 :
    pcp044_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_17 :
    pcp044_odBoxOk 24
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_18 :
    pcp044_odBoxOk 24
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_19 :
    pcp044_odBoxOk 24
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_20 :
    pcp044_odBoxOk 24
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_21 :
    pcp044_odBoxOk 24
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_22 :
    pcp044_odBoxOk 24
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_23 :
    pcp044_odBoxOk 24
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_24 :
    pcp044_odBoxOk 24
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od24_s0_25 :
    pcp044_odBoxOk 24
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp044_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 4, true⟩, ⟨51, 52, 2, 23, 9, 1, false⟩, ⟨52, 53, 2, 22, 6, 1, false⟩,
   ⟨53, 54, 2, 22, 5, 1, false⟩, ⟨54, 55, 2, 21, 5, 1, false⟩, ⟨55, 56, 2, 21, 5, 1, false⟩,
   ⟨28, 29, 1, 20, 8, 1, false⟩, ⟨29, 30, 1, 19, 7, 1, false⟩, ⟨30, 31, 1, 18, 6, 1, false⟩,
   ⟨31, 32, 1, 17, 5, 1, false⟩, ⟨32, 33, 1, 16, 7, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 3, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp044_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 24 48 1 48 1 50 2 pcp044_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od24_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od24_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 24
        50 2 48 1) :=
  pcp044_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp044_od24_s0_boxes rfl pcp044_od24_s0_ok

theorem pcp044_od25_s0_0 :
    pcp044_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_1 :
    pcp044_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_2 :
    pcp044_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_3 :
    pcp044_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_4 :
    pcp044_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_5 :
    pcp044_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_6 :
    pcp044_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_7 :
    pcp044_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_8 :
    pcp044_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_9 :
    pcp044_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_10 :
    pcp044_odBoxOk 25
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_11 :
    pcp044_odBoxOk 25
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_12 :
    pcp044_odBoxOk 25
      ⟨131, 135, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_13 :
    pcp044_odBoxOk 25
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_14 :
    pcp044_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_15 :
    pcp044_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_16 :
    pcp044_odBoxOk 25
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_17 :
    pcp044_odBoxOk 25
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_18 :
    pcp044_odBoxOk 25
      ⟨155, 163, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_19 :
    pcp044_odBoxOk 25
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_20 :
    pcp044_odBoxOk 25
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_21 :
    pcp044_odBoxOk 25
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od25_s0_22 :
    pcp044_odBoxOk 25
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 123, 4, 18, 6, 1, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩, ⟨127, 131, 4, 17, 7, 1, false⟩,
   ⟨131, 135, 4, 16, 6, 1, false⟩, ⟨135, 139, 4, 15, 7, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 163, 4, 10, 7, 1, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp044_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 25 48 1 384 8 52 2 pcp044_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od25_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od25_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 25
        52 2 384 8) :=
  pcp044_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp044_od25_s0_boxes rfl pcp044_od25_s0_ok

theorem pcp044_od26_s0_0 :
    pcp044_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_1 :
    pcp044_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_2 :
    pcp044_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_3 :
    pcp044_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_4 :
    pcp044_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_5 :
    pcp044_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_6 :
    pcp044_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_7 :
    pcp044_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_8 :
    pcp044_odBoxOk 26
      ⟨65, 67, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_9 :
    pcp044_odBoxOk 26
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_10 :
    pcp044_odBoxOk 26
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_11 :
    pcp044_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_12 :
    pcp044_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_13 :
    pcp044_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_14 :
    pcp044_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_15 :
    pcp044_odBoxOk 26
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_16 :
    pcp044_odBoxOk 26
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_17 :
    pcp044_odBoxOk 26
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_18 :
    pcp044_odBoxOk 26
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_19 :
    pcp044_odBoxOk 26
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_20 :
    pcp044_odBoxOk 26
      ⟨89, 91, 2, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_21 :
    pcp044_odBoxOk 26
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od26_s0_22 :
    pcp044_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 8, 4, true⟩, ⟨55, 56, 2, 21, 8, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 58, 2, 20, 5, 1, false⟩, ⟨58, 59, 2, 19, 5, 1, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩,
   ⟨61, 63, 2, 18, 6, 1, false⟩, ⟨63, 65, 2, 17, 6, 1, false⟩, ⟨65, 67, 2, 16, 7, 0, false⟩,
   ⟨67, 69, 2, 15, 6, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 3, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp044_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 26 48 1 96 2 54 2 pcp044_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od26_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od26_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 26
        54 2 96 2) :=
  pcp044_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp044_od26_s0_boxes rfl pcp044_od26_s0_ok

theorem pcp044_od27_s0_0 :
    pcp044_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_1 :
    pcp044_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_2 :
    pcp044_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_3 :
    pcp044_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_4 :
    pcp044_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_5 :
    pcp044_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_6 :
    pcp044_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_7 :
    pcp044_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_8 :
    pcp044_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_9 :
    pcp044_odBoxOk 27
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_10 :
    pcp044_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_11 :
    pcp044_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_12 :
    pcp044_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_13 :
    pcp044_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_14 :
    pcp044_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_15 :
    pcp044_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_16 :
    pcp044_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_17 :
    pcp044_odBoxOk 27
      ⟨161, 169, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_18 :
    pcp044_odBoxOk 27
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_19 :
    pcp044_odBoxOk 27
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od27_s0_20 :
    pcp044_odBoxOk 27
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp044_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 1, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩,
   ⟨129, 133, 4, 16, 8, 1, false⟩, ⟨133, 137, 4, 15, 7, 1, false⟩, ⟨137, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 145, 4, 13, 7, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 169, 4, 8, 7, 1, false⟩,
   ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp044_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 27 48 1 384 8 56 2 pcp044_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od27_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od27_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 27
        56 2 384 8) :=
  pcp044_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp044_od27_s0_boxes rfl pcp044_od27_s0_ok

theorem pcp044_od28_s0_0 :
    pcp044_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_1 :
    pcp044_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_2 :
    pcp044_odBoxOk 28
      ⟨60, 61, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_3 :
    pcp044_odBoxOk 28
      ⟨61, 62, 2, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_4 :
    pcp044_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_5 :
    pcp044_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_6 :
    pcp044_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_7 :
    pcp044_odBoxOk 28
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_8 :
    pcp044_odBoxOk 28
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_9 :
    pcp044_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_10 :
    pcp044_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_11 :
    pcp044_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_12 :
    pcp044_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_13 :
    pcp044_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_14 :
    pcp044_odBoxOk 28
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_15 :
    pcp044_odBoxOk 28
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_16 :
    pcp044_odBoxOk 28
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_17 :
    pcp044_odBoxOk 28
      ⟨44, 45, 1, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_18 :
    pcp044_odBoxOk 28
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od28_s0_19 :
    pcp044_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp044_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 5, 1, false⟩,
   ⟨61, 62, 2, 18, 5, 1, false⟩, ⟨31, 32, 1, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 6, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 7, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 3, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp044_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 28 48 1 48 1 58 2 pcp044_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od28_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od28_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 28
        58 2 48 1) :=
  pcp044_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp044_od28_s0_boxes rfl pcp044_od28_s0_ok

theorem pcp044_od29_s0_0 :
    pcp044_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_1 :
    pcp044_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_2 :
    pcp044_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_3 :
    pcp044_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_4 :
    pcp044_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_5 :
    pcp044_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_6 :
    pcp044_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_7 :
    pcp044_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_8 :
    pcp044_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_9 :
    pcp044_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_10 :
    pcp044_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_11 :
    pcp044_odBoxOk 29
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_12 :
    pcp044_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_13 :
    pcp044_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_14 :
    pcp044_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_15 :
    pcp044_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_16 :
    pcp044_odBoxOk 29
      ⟨167, 175, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_17 :
    pcp044_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp044_od29_s0_18 :
    pcp044_odBoxOk 29
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp044_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 1, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 133, 4, 16, 6, 1, false⟩, ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 6, 1, false⟩, ⟨147, 151, 4, 12, 8, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 175, 4, 7, 6, 1, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp044_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp044_pPos pcp044_pNeg pcp044_pPosCol pcp044_pNegCol
      1030 1034 2685 2705 2000 29 48 1 192 4 60 2 pcp044_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp044_od29_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp044_od29_s0 :
    OnRect 1030 1034 2685 2705 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp044_alpha 48 1 29
        60 2 192 4) :=
  pcp044_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp044_od29_s0_boxes rfl pcp044_od29_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
