/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 12 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od15_s0_0 :
    pcp045_odBoxOk 15
      ⟨64, 65, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_1 :
    pcp045_odBoxOk 15
      ⟨65, 66, 4, 32, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_2 :
    pcp045_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_3 :
    pcp045_odBoxOk 15
      ⟨67, 68, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_4 :
    pcp045_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_5 :
    pcp045_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_6 :
    pcp045_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_7 :
    pcp045_odBoxOk 15
      ⟨71, 72, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_8 :
    pcp045_odBoxOk 15
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_9 :
    pcp045_odBoxOk 15
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_10 :
    pcp045_odBoxOk 15
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_11 :
    pcp045_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_12 :
    pcp045_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_13 :
    pcp045_odBoxOk 15
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_14 :
    pcp045_odBoxOk 15
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_15 :
    pcp045_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_16 :
    pcp045_odBoxOk 15
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_17 :
    pcp045_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_18 :
    pcp045_odBoxOk 15
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_19 :
    pcp045_odBoxOk 15
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_20 :
    pcp045_odBoxOk 15
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_21 :
    pcp045_odBoxOk 15
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_22 :
    pcp045_odBoxOk 15
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_23 :
    pcp045_odBoxOk 15
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_24 :
    pcp045_odBoxOk 15
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_25 :
    pcp045_odBoxOk 15
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_26 :
    pcp045_odBoxOk 15
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_27 :
    pcp045_odBoxOk 15
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_28 :
    pcp045_odBoxOk 15
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_29 :
    pcp045_odBoxOk 15
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_30 :
    pcp045_odBoxOk 15
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_31 :
    pcp045_odBoxOk 15
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_32 :
    pcp045_odBoxOk 15
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_33 :
    pcp045_odBoxOk 15
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_34 :
    pcp045_odBoxOk 15
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_35 :
    pcp045_odBoxOk 15
      ⟨77, 81, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_36 :
    pcp045_odBoxOk 15
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_37 :
    pcp045_odBoxOk 15
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_38 :
    pcp045_odBoxOk 15
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od15_s0_39 :
    pcp045_odBoxOk 15
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 7, 1, true⟩, ⟨65, 66, 4, 32, 7, 1, true⟩, ⟨66, 67, 4, 32, 7, 1, false⟩,
   ⟨67, 68, 4, 32, 7, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨70, 71, 4, 31, 6, 1, false⟩, ⟨71, 72, 4, 31, 5, 1, false⟩, ⟨36, 37, 2, 30, 8, 1, false⟩,
   ⟨37, 38, 2, 30, 7, 1, false⟩, ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩,
   ⟨40, 41, 2, 28, 6, 1, false⟩, ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩,
   ⟨43, 44, 2, 27, 6, 0, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩,
   ⟨46, 47, 2, 25, 5, 0, false⟩, ⟨47, 48, 2, 25, 5, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩,
   ⟨49, 51, 2, 24, 7, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 4, 0, false⟩, ⟨75, 77, 2, 11, 4, 0, false⟩, ⟨77, 81, 2, 10, 7, 1, false⟩,
   ⟨81, 85, 2, 8, 6, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 15 48 1 192 4 64 4 pcp045_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od15_s0_39 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od15_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 15
        64 4 192 4) :=
  pcp045_oddSeg 15 64 4 (by decide) 192 4 (by decide)
    pcp045_od15_s0_boxes rfl pcp045_od15_s0_ok

theorem pcp045_od16_s0_0 :
    pcp045_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_1 :
    pcp045_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_2 :
    pcp045_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_3 :
    pcp045_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_4 :
    pcp045_odBoxOk 16
      ⟨36, 37, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_5 :
    pcp045_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_6 :
    pcp045_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_7 :
    pcp045_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_8 :
    pcp045_odBoxOk 16
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_9 :
    pcp045_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_10 :
    pcp045_odBoxOk 16
      ⟨21, 22, 1, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_11 :
    pcp045_odBoxOk 16
      ⟨22, 23, 1, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_12 :
    pcp045_odBoxOk 16
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_13 :
    pcp045_odBoxOk 16
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_14 :
    pcp045_odBoxOk 16
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_15 :
    pcp045_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_16 :
    pcp045_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_17 :
    pcp045_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_18 :
    pcp045_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_19 :
    pcp045_odBoxOk 16
      ⟨30, 32, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_20 :
    pcp045_odBoxOk 16
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_21 :
    pcp045_odBoxOk 16
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_22 :
    pcp045_odBoxOk 16
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_23 :
    pcp045_odBoxOk 16
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_24 :
    pcp045_odBoxOk 16
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_25 :
    pcp045_odBoxOk 16
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_26 :
    pcp045_odBoxOk 16
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od16_s0_27 :
    pcp045_odBoxOk 16
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 8, 1, false⟩, ⟨37, 38, 2, 30, 7, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨21, 22, 1, 27, 8, 1, false⟩, ⟨22, 23, 1, 26, 6, 1, false⟩,
   ⟨23, 24, 1, 25, 7, 0, false⟩, ⟨24, 25, 1, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 32, 1, 18, 8, 1, false⟩, ⟨32, 34, 1, 16, 7, 0, false⟩,
   ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp045_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 16 48 1 48 1 68 4 pcp045_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od16_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od16_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 16
        68 4 48 1) :=
  pcp045_oddSeg 16 68 4 (by decide) 48 1 (by decide)
    pcp045_od16_s0_boxes rfl pcp045_od16_s0_ok

theorem pcp045_od17_s0_0 :
    pcp045_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_1 :
    pcp045_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_2 :
    pcp045_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_3 :
    pcp045_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_4 :
    pcp045_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_5 :
    pcp045_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_6 :
    pcp045_odBoxOk 17
      ⟨39, 40, 2, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_7 :
    pcp045_odBoxOk 17
      ⟨40, 41, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_8 :
    pcp045_odBoxOk 17
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_9 :
    pcp045_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_10 :
    pcp045_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_11 :
    pcp045_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_12 :
    pcp045_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_13 :
    pcp045_odBoxOk 17
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_14 :
    pcp045_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_15 :
    pcp045_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_16 :
    pcp045_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_17 :
    pcp045_odBoxOk 17
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_18 :
    pcp045_odBoxOk 17
      ⟨51, 53, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_19 :
    pcp045_odBoxOk 17
      ⟨53, 55, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_20 :
    pcp045_odBoxOk 17
      ⟨55, 57, 2, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_21 :
    pcp045_odBoxOk 17
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_22 :
    pcp045_odBoxOk 17
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_23 :
    pcp045_odBoxOk 17
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_24 :
    pcp045_odBoxOk 17
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_25 :
    pcp045_odBoxOk 17
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_26 :
    pcp045_odBoxOk 17
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_27 :
    pcp045_odBoxOk 17
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_28 :
    pcp045_odBoxOk 17
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_29 :
    pcp045_odBoxOk 17
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_30 :
    pcp045_odBoxOk 17
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_31 :
    pcp045_odBoxOk 17
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_32 :
    pcp045_odBoxOk 17
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_33 :
    pcp045_odBoxOk 17
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_34 :
    pcp045_odBoxOk 17
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_35 :
    pcp045_odBoxOk 17
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od17_s0_36 :
    pcp045_odBoxOk 17
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 78, 4, 29, 6, 1, false⟩,
   ⟨39, 40, 2, 29, 8, 1, false⟩, ⟨40, 41, 2, 28, 7, 1, false⟩, ⟨41, 42, 2, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 6, 1, false⟩, ⟨43, 44, 2, 27, 6, 1, false⟩, ⟨44, 45, 2, 26, 5, 1, false⟩,
   ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨46, 47, 2, 25, 7, 0, false⟩, ⟨47, 48, 2, 25, 6, 0, false⟩,
   ⟨48, 49, 2, 24, 5, 0, false⟩, ⟨49, 50, 2, 24, 5, 0, false⟩, ⟨50, 51, 2, 23, 5, 0, false⟩,
   ⟨51, 53, 2, 23, 7, 1, false⟩, ⟨53, 55, 2, 22, 6, 1, false⟩, ⟨55, 57, 2, 21, 8, 0, false⟩,
   ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 4, 0, false⟩, ⟨79, 81, 2, 9, 4, 0, false⟩,
   ⟨81, 85, 2, 8, 7, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 17 48 1 192 4 72 4 pcp045_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od17_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od17_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 17
        72 4 192 4) :=
  pcp045_oddSeg 17 72 4 (by decide) 192 4 (by decide)
    pcp045_od17_s0_boxes rfl pcp045_od17_s0_ok

theorem pcp045_od18_s0_0 :
    pcp045_odBoxOk 18
      ⟨38, 39, 2, 29, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_1 :
    pcp045_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_2 :
    pcp045_odBoxOk 18
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_3 :
    pcp045_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_4 :
    pcp045_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_5 :
    pcp045_odBoxOk 18
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_6 :
    pcp045_odBoxOk 18
      ⟨87, 89, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_7 :
    pcp045_odBoxOk 18
      ⟨89, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_8 :
    pcp045_odBoxOk 18
      ⟨93, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_9 :
    pcp045_odBoxOk 18
      ⟨97, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_10 :
    pcp045_odBoxOk 18
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_11 :
    pcp045_odBoxOk 18
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_12 :
    pcp045_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_13 :
    pcp045_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_14 :
    pcp045_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_15 :
    pcp045_odBoxOk 18
      ⟨121, 129, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_16 :
    pcp045_odBoxOk 18
      ⟨129, 137, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_17 :
    pcp045_odBoxOk 18
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_18 :
    pcp045_odBoxOk 18
      ⟨145, 153, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_19 :
    pcp045_odBoxOk 18
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_20 :
    pcp045_odBoxOk 18
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_21 :
    pcp045_odBoxOk 18
      ⟨169, 177, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_22 :
    pcp045_odBoxOk 18
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od18_s0_23 :
    pcp045_odBoxOk 18
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 9, 4, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩, ⟨79, 81, 4, 29, 8, 1, false⟩,
   ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩, ⟨85, 87, 4, 27, 6, 1, false⟩,
   ⟨87, 89, 4, 27, 5, 1, false⟩, ⟨89, 93, 4, 26, 7, 1, false⟩, ⟨93, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 101, 4, 24, 6, 0, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 129, 4, 18, 7, 1, false⟩, ⟨129, 137, 4, 16, 6, 0, false⟩, ⟨137, 145, 4, 14, 6, 0, false⟩,
   ⟨145, 153, 4, 12, 6, 0, false⟩, ⟨153, 161, 4, 10, 5, 0, false⟩, ⟨161, 169, 4, 8, 5, 0, false⟩,
   ⟨169, 177, 4, 6, 5, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp045_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 18 48 1 384 8 38 2 pcp045_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od18_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od18_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 18
        38 2 384 8) :=
  pcp045_oddSeg 18 38 2 (by decide) 384 8 (by decide)
    pcp045_od18_s0_boxes rfl pcp045_od18_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
