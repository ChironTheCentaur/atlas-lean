/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP023Core

/-!
# Parent Odd Continuum Chunk 12 for `[5177/10000,324/625]x[1399/1000,3499/2500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp023_od16_s0_0 :
    pcp023_odBoxOk 16
      ⟨68, 69, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_1 :
    pcp023_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_2 :
    pcp023_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_3 :
    pcp023_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_4 :
    pcp023_odBoxOk 16
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_5 :
    pcp023_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_6 :
    pcp023_odBoxOk 16
      ⟨38, 39, 2, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_7 :
    pcp023_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_8 :
    pcp023_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_9 :
    pcp023_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_10 :
    pcp023_odBoxOk 16
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_11 :
    pcp023_odBoxOk 16
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_12 :
    pcp023_odBoxOk 16
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_13 :
    pcp023_odBoxOk 16
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_14 :
    pcp023_odBoxOk 16
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_15 :
    pcp023_odBoxOk 16
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_16 :
    pcp023_odBoxOk 16
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_17 :
    pcp023_odBoxOk 16
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_18 :
    pcp023_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_19 :
    pcp023_odBoxOk 16
      ⟨59, 61, 2, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_20 :
    pcp023_odBoxOk 16
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_21 :
    pcp023_odBoxOk 16
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_22 :
    pcp023_odBoxOk 16
      ⟨69, 73, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_23 :
    pcp023_odBoxOk 16
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_24 :
    pcp023_odBoxOk 16
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_25 :
    pcp023_odBoxOk 16
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_26 :
    pcp023_odBoxOk 16
      ⟨85, 89, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_27 :
    pcp023_odBoxOk 16
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od16_s0_28 :
    pcp023_odBoxOk 16
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp023_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 6, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 8, 1, false⟩, ⟨37, 38, 2, 30, 7, 1, false⟩,
   ⟨38, 39, 2, 29, 7, 0, false⟩, ⟨39, 40, 2, 29, 6, 0, false⟩, ⟨40, 41, 2, 28, 6, 0, false⟩,
   ⟨41, 42, 2, 28, 5, 0, false⟩, ⟨42, 43, 2, 27, 5, 0, false⟩, ⟨43, 45, 2, 27, 8, 0, false⟩,
   ⟨45, 47, 2, 26, 6, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩, ⟨49, 51, 2, 24, 5, 0, false⟩,
   ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 4, 0, false⟩, ⟨61, 65, 2, 18, 7, 0, false⟩,
   ⟨65, 69, 2, 16, 6, 0, false⟩, ⟨69, 73, 2, 14, 5, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩,
   ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 4, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp023_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 16 48 1 192 4 68 4 pcp023_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od16_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od16_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 16
        68 4 192 4) :=
  pcp023_oddSeg 16 68 4 (by decide) 192 4 (by decide)
    pcp023_od16_s0_boxes rfl pcp023_od16_s0_ok

theorem pcp023_od17_s0_0 :
    pcp023_odBoxOk 17
      ⟨72, 73, 4, 30, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_1 :
    pcp023_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_2 :
    pcp023_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_3 :
    pcp023_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_4 :
    pcp023_odBoxOk 17
      ⟨38, 39, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_5 :
    pcp023_odBoxOk 17
      ⟨39, 40, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_6 :
    pcp023_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_7 :
    pcp023_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_8 :
    pcp023_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_9 :
    pcp023_odBoxOk 17
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_10 :
    pcp023_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_11 :
    pcp023_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_12 :
    pcp023_odBoxOk 17
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_13 :
    pcp023_odBoxOk 17
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_14 :
    pcp023_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_15 :
    pcp023_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_16 :
    pcp023_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_17 :
    pcp023_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_18 :
    pcp023_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_19 :
    pcp023_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_20 :
    pcp023_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_21 :
    pcp023_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_22 :
    pcp023_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_23 :
    pcp023_odBoxOk 17
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_24 :
    pcp023_odBoxOk 17
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_25 :
    pcp023_odBoxOk 17
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_26 :
    pcp023_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_27 :
    pcp023_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_28 :
    pcp023_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od17_s0_29 :
    pcp023_odBoxOk 17
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp023_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 8, 0, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨38, 39, 2, 29, 9, 1, false⟩, ⟨39, 40, 2, 29, 7, 1, false⟩,
   ⟨40, 41, 2, 28, 7, 0, false⟩, ⟨41, 42, 2, 28, 6, 0, false⟩, ⟨42, 43, 2, 27, 6, 0, false⟩,
   ⟨43, 44, 2, 27, 5, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩,
   ⟨23, 24, 1, 25, 8, 1, false⟩, ⟨24, 25, 1, 24, 7, 0, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩,
   ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 4, 0, false⟩,
   ⟨35, 37, 1, 13, 7, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp023_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 17 48 1 48 1 72 4 pcp023_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od17_s0_29 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od17_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 17
        72 4 48 1) :=
  pcp023_oddSeg 17 72 4 (by decide) 48 1 (by decide)
    pcp023_od17_s0_boxes rfl pcp023_od17_s0_ok

theorem pcp023_od18_s0_0 :
    pcp023_odBoxOk 18
      ⟨76, 77, 4, 29, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_1 :
    pcp023_odBoxOk 18
      ⟨77, 78, 4, 29, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_2 :
    pcp023_odBoxOk 18
      ⟨78, 79, 4, 29, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_3 :
    pcp023_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_4 :
    pcp023_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_5 :
    pcp023_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_6 :
    pcp023_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_7 :
    pcp023_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_8 :
    pcp023_odBoxOk 18
      ⟨89, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_9 :
    pcp023_odBoxOk 18
      ⟨93, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_10 :
    pcp023_odBoxOk 18
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_11 :
    pcp023_odBoxOk 18
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_12 :
    pcp023_odBoxOk 18
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_13 :
    pcp023_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_14 :
    pcp023_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_15 :
    pcp023_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_16 :
    pcp023_odBoxOk 18
      ⟨121, 129, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_17 :
    pcp023_odBoxOk 18
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_18 :
    pcp023_odBoxOk 18
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_19 :
    pcp023_odBoxOk 18
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_20 :
    pcp023_odBoxOk 18
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_21 :
    pcp023_odBoxOk 18
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_22 :
    pcp023_odBoxOk 18
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_23 :
    pcp023_odBoxOk 18
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od18_s0_24 :
    pcp023_odBoxOk 18
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp023_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 6, 0, true⟩, ⟨77, 78, 4, 29, 7, 0, true⟩, ⟨78, 79, 4, 29, 9, 0, false⟩,
   ⟨79, 81, 4, 29, 8, 1, false⟩, ⟨81, 83, 4, 28, 7, 0, false⟩, ⟨83, 85, 4, 28, 6, 0, false⟩,
   ⟨85, 87, 4, 27, 6, 0, false⟩, ⟨87, 89, 4, 27, 5, 0, false⟩, ⟨89, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 97, 4, 25, 6, 0, false⟩, ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 5, 0, false⟩,
   ⟨105, 109, 4, 22, 5, 0, false⟩, ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 129, 4, 18, 8, 0, false⟩, ⟨129, 137, 4, 16, 6, 0, false⟩,
   ⟨137, 145, 4, 14, 6, 0, false⟩, ⟨145, 153, 4, 12, 5, 0, false⟩, ⟨153, 161, 4, 10, 5, 0, false⟩,
   ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp023_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 18 48 1 384 8 76 4 pcp023_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od18_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od18_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 18
        76 4 384 8) :=
  pcp023_oddSeg 18 76 4 (by decide) 384 8 (by decide)
    pcp023_od18_s0_boxes rfl pcp023_od18_s0_ok

theorem pcp023_od19_s0_0 :
    pcp023_odBoxOk 19
      ⟨80, 81, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_1 :
    pcp023_odBoxOk 19
      ⟨81, 82, 4, 28, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_2 :
    pcp023_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_3 :
    pcp023_odBoxOk 19
      ⟨83, 85, 4, 28, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_4 :
    pcp023_odBoxOk 19
      ⟨85, 87, 4, 27, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_5 :
    pcp023_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_6 :
    pcp023_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_7 :
    pcp023_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_8 :
    pcp023_odBoxOk 19
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_9 :
    pcp023_odBoxOk 19
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_10 :
    pcp023_odBoxOk 19
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_11 :
    pcp023_odBoxOk 19
      ⟨101, 105, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_12 :
    pcp023_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_13 :
    pcp023_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_14 :
    pcp023_odBoxOk 19
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_15 :
    pcp023_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_16 :
    pcp023_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_17 :
    pcp023_odBoxOk 19
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_18 :
    pcp023_odBoxOk 19
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_19 :
    pcp023_odBoxOk 19
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_20 :
    pcp023_odBoxOk 19
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_21 :
    pcp023_odBoxOk 19
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_22 :
    pcp023_odBoxOk 19
      ⟨145, 153, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_23 :
    pcp023_odBoxOk 19
      ⟨153, 161, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_24 :
    pcp023_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_25 :
    pcp023_odBoxOk 19
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_26 :
    pcp023_odBoxOk 19
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od19_s0_27 :
    pcp023_odBoxOk 19
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp023_od19_s0_boxes : List OddFastBox :=
  [⟨80, 81, 4, 28, 6, 0, true⟩, ⟨81, 82, 4, 28, 6, 0, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩,
   ⟨83, 85, 4, 28, 10, 1, false⟩, ⟨85, 87, 4, 27, 8, 0, false⟩, ⟨87, 89, 4, 27, 6, 0, false⟩,
   ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 6, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩,
   ⟨95, 97, 4, 25, 5, 0, false⟩, ⟨97, 101, 4, 24, 8, 1, false⟩, ⟨101, 105, 4, 23, 7, 0, false⟩,
   ⟨105, 109, 4, 22, 6, 0, false⟩, ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩,
   ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 153, 4, 12, 7, 0, false⟩, ⟨153, 161, 4, 10, 6, 0, false⟩,
   ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp023_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 19 48 1 384 8 80 4 pcp023_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od19_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od19_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 19
        80 4 384 8) :=
  pcp023_oddSeg 19 80 4 (by decide) 384 8 (by decide)
    pcp023_od19_s0_boxes rfl pcp023_od19_s0_ok

theorem pcp023_od20_s0_0 :
    pcp023_odBoxOk 20
      ⟨42, 43, 2, 27, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_1 :
    pcp023_odBoxOk 20
      ⟨86, 87, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_2 :
    pcp023_odBoxOk 20
      ⟨87, 89, 4, 27, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_3 :
    pcp023_odBoxOk 20
      ⟨89, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_4 :
    pcp023_odBoxOk 20
      ⟨91, 93, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_5 :
    pcp023_odBoxOk 20
      ⟨93, 97, 4, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_6 :
    pcp023_odBoxOk 20
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_7 :
    pcp023_odBoxOk 20
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_8 :
    pcp023_odBoxOk 20
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_9 :
    pcp023_odBoxOk 20
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_10 :
    pcp023_odBoxOk 20
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_11 :
    pcp023_odBoxOk 20
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_12 :
    pcp023_odBoxOk 20
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_13 :
    pcp023_odBoxOk 20
      ⟨125, 133, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_14 :
    pcp023_odBoxOk 20
      ⟨133, 141, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_15 :
    pcp023_odBoxOk 20
      ⟨141, 149, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_16 :
    pcp023_odBoxOk 20
      ⟨149, 157, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_17 :
    pcp023_odBoxOk 20
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_18 :
    pcp023_odBoxOk 20
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_19 :
    pcp023_odBoxOk 20
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od20_s0_20 :
    pcp023_odBoxOk 20
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp023_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 9, 4, true⟩, ⟨86, 87, 4, 27, 6, 0, false⟩, ⟨87, 89, 4, 27, 11, 0, false⟩,
   ⟨89, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 6, 0, false⟩, ⟨93, 97, 4, 25, 9, 1, false⟩,
   ⟨97, 101, 4, 24, 7, 0, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 133, 4, 17, 7, 0, false⟩, ⟨133, 141, 4, 15, 6, 0, false⟩,
   ⟨141, 149, 4, 13, 5, 0, false⟩, ⟨149, 157, 4, 11, 5, 0, false⟩, ⟨157, 165, 4, 9, 5, 0, false⟩,
   ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp023_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 20 48 1 192 4 42 2 pcp023_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od20_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od20_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 20
        42 2 192 4) :=
  pcp023_oddSeg 20 42 2 (by decide) 192 4 (by decide)
    pcp023_od20_s0_boxes rfl pcp023_od20_s0_ok

theorem pcp023_od21_s0_0 :
    pcp023_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_1 :
    pcp023_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_2 :
    pcp023_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_3 :
    pcp023_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_4 :
    pcp023_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_5 :
    pcp023_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_6 :
    pcp023_odBoxOk 21
      ⟨99, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_7 :
    pcp023_odBoxOk 21
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_8 :
    pcp023_odBoxOk 21
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_9 :
    pcp023_odBoxOk 21
      ⟨107, 111, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_10 :
    pcp023_odBoxOk 21
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_11 :
    pcp023_odBoxOk 21
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_12 :
    pcp023_odBoxOk 21
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_13 :
    pcp023_odBoxOk 21
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_14 :
    pcp023_odBoxOk 21
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_15 :
    pcp023_odBoxOk 21
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_16 :
    pcp023_odBoxOk 21
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_17 :
    pcp023_odBoxOk 21
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_18 :
    pcp023_odBoxOk 21
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_19 :
    pcp023_odBoxOk 21
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_20 :
    pcp023_odBoxOk 21
      ⟨151, 159, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_21 :
    pcp023_odBoxOk 21
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_22 :
    pcp023_odBoxOk 21
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_23 :
    pcp023_odBoxOk 21
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od21_s0_24 :
    pcp023_odBoxOk 21
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp023_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 0, true⟩, ⟨90, 91, 4, 26, 6, 0, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 95, 4, 25, 7, 0, false⟩, ⟨95, 97, 4, 25, 6, 0, false⟩, ⟨97, 99, 4, 24, 6, 0, false⟩,
   ⟨99, 101, 4, 24, 5, 0, false⟩, ⟨101, 103, 4, 23, 5, 0, false⟩, ⟨103, 107, 4, 23, 7, 1, false⟩,
   ⟨107, 111, 4, 22, 7, 0, false⟩, ⟨111, 115, 4, 21, 6, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩,
   ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 7, 0, false⟩,
   ⟨159, 167, 4, 9, 6, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp023_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 21 48 1 192 4 44 2 pcp023_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od21_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od21_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 21
        44 2 192 4) :=
  pcp023_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp023_od21_s0_boxes rfl pcp023_od21_s0_ok

theorem pcp023_od22_s0_0 :
    pcp023_odBoxOk 22
      ⟨46, 47, 2, 25, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_1 :
    pcp023_odBoxOk 22
      ⟨94, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_2 :
    pcp023_odBoxOk 22
      ⟨95, 97, 4, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_3 :
    pcp023_odBoxOk 22
      ⟨97, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_4 :
    pcp023_odBoxOk 22
      ⟨99, 103, 4, 24, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_5 :
    pcp023_odBoxOk 22
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_6 :
    pcp023_odBoxOk 22
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_7 :
    pcp023_odBoxOk 22
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_8 :
    pcp023_odBoxOk 22
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_9 :
    pcp023_odBoxOk 22
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_10 :
    pcp023_odBoxOk 22
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_11 :
    pcp023_odBoxOk 22
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_12 :
    pcp023_odBoxOk 22
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_13 :
    pcp023_odBoxOk 22
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_14 :
    pcp023_odBoxOk 22
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_15 :
    pcp023_odBoxOk 22
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_16 :
    pcp023_odBoxOk 22
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_17 :
    pcp023_odBoxOk 22
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od22_s0_18 :
    pcp023_odBoxOk 22
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp023_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 9, 0, true⟩, ⟨94, 95, 4, 25, 6, 0, false⟩, ⟨95, 97, 4, 25, 7, 0, false⟩,
   ⟨97, 99, 4, 24, 6, 0, false⟩, ⟨99, 103, 4, 24, 9, 1, false⟩, ⟨103, 107, 4, 23, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 135, 4, 17, 7, 0, false⟩,
   ⟨135, 143, 4, 15, 6, 0, false⟩, ⟨143, 151, 4, 13, 6, 0, false⟩, ⟨151, 159, 4, 11, 5, 0, false⟩,
   ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp023_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 22 48 1 192 4 46 2 pcp023_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od22_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od22_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 22
        46 2 192 4) :=
  pcp023_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp023_od22_s0_boxes rfl pcp023_od22_s0_ok

theorem pcp023_od23_s0_0 :
    pcp023_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_1 :
    pcp023_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_2 :
    pcp023_odBoxOk 23
      ⟨99, 101, 4, 24, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_3 :
    pcp023_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_4 :
    pcp023_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_5 :
    pcp023_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_6 :
    pcp023_odBoxOk 23
      ⟨107, 111, 4, 22, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_7 :
    pcp023_odBoxOk 23
      ⟨111, 115, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_8 :
    pcp023_odBoxOk 23
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_9 :
    pcp023_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_10 :
    pcp023_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_11 :
    pcp023_odBoxOk 23
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_12 :
    pcp023_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_13 :
    pcp023_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_14 :
    pcp023_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_15 :
    pcp023_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_16 :
    pcp023_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_17 :
    pcp023_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_18 :
    pcp023_odBoxOk 23
      ⟨155, 163, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_19 :
    pcp023_odBoxOk 23
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_20 :
    pcp023_odBoxOk 23
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_21 :
    pcp023_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od23_s0_22 :
    pcp023_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp023_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 0, true⟩, ⟨98, 99, 4, 24, 6, 0, false⟩, ⟨99, 101, 4, 24, 9, 0, false⟩,
   ⟨101, 103, 4, 23, 6, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩, ⟨105, 107, 4, 22, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 9, 1, false⟩, ⟨111, 115, 4, 21, 7, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩,
   ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 163, 4, 10, 8, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp023_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 23 48 1 384 8 48 2 pcp023_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od23_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od23_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 23
        48 2 384 8) :=
  pcp023_oddSeg 23 48 2 (by decide) 384 8 (by decide)
    pcp023_od23_s0_boxes rfl pcp023_od23_s0_ok

theorem pcp023_od24_s0_0 :
    pcp023_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_1 :
    pcp023_odBoxOk 24
      ⟨51, 52, 2, 23, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_2 :
    pcp023_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_3 :
    pcp023_odBoxOk 24
      ⟨53, 55, 2, 22, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_4 :
    pcp023_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_5 :
    pcp023_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_6 :
    pcp023_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_7 :
    pcp023_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_8 :
    pcp023_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_9 :
    pcp023_odBoxOk 24
      ⟨65, 69, 2, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_10 :
    pcp023_odBoxOk 24
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_11 :
    pcp023_odBoxOk 24
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_12 :
    pcp023_odBoxOk 24
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_13 :
    pcp023_odBoxOk 24
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_14 :
    pcp023_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_15 :
    pcp023_odBoxOk 24
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od24_s0_16 :
    pcp023_odBoxOk 24
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp023_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 0, true⟩, ⟨51, 52, 2, 23, 12, 1, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 9, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 69, 2, 16, 7, 0, false⟩, ⟨69, 73, 2, 14, 6, 0, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩,
   ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp023_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 24 48 1 192 4 50 2 pcp023_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od24_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od24_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 24
        50 2 192 4) :=
  pcp023_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp023_od24_s0_boxes rfl pcp023_od24_s0_ok

theorem pcp023_od25_s0_0 :
    pcp023_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_1 :
    pcp023_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_2 :
    pcp023_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_3 :
    pcp023_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_4 :
    pcp023_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_5 :
    pcp023_odBoxOk 25
      ⟨113, 117, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_6 :
    pcp023_odBoxOk 25
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_7 :
    pcp023_odBoxOk 25
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_8 :
    pcp023_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_9 :
    pcp023_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_10 :
    pcp023_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_11 :
    pcp023_odBoxOk 25
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_12 :
    pcp023_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_13 :
    pcp023_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_14 :
    pcp023_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_15 :
    pcp023_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_16 :
    pcp023_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_17 :
    pcp023_odBoxOk 25
      ⟨161, 169, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_18 :
    pcp023_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_19 :
    pcp023_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp023_od25_s0_20 :
    pcp023_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp023_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨106, 107, 4, 22, 5, 0, false⟩, ⟨107, 109, 4, 22, 7, 0, false⟩,
   ⟨109, 111, 4, 21, 6, 0, false⟩, ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 8, 1, false⟩,
   ⟨117, 121, 4, 19, 7, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 169, 4, 8, 7, 0, false⟩,
   ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp023_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp023_pPos pcp023_pNeg pcp023_pPosCol pcp023_pNegCol
      5177 5184 13990 13996 10000 25 48 1 384 8 52 2 pcp023_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp023_od25_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp023_od25_s0 :
    OnRect 5177 5184 13990 13996 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp023_alpha 48 1 25
        52 2 384 8) :=
  pcp023_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp023_od25_s0_boxes rfl pcp023_od25_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
