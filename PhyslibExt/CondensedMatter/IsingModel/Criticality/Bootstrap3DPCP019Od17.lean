/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP019Core

/-!
# Parent Odd Continuum Chunk 17 for `[1027/2000,103/200]x[517/400,521/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp019_od29_s0_0 :
    pcp019_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_1 :
    pcp019_odBoxOk 29
      ⟨61, 62, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_2 :
    pcp019_odBoxOk 29
      ⟨62, 63, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_3 :
    pcp019_odBoxOk 29
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_4 :
    pcp019_odBoxOk 29
      ⟨64, 65, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_5 :
    pcp019_odBoxOk 29
      ⟨65, 66, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_6 :
    pcp019_odBoxOk 29
      ⟨66, 67, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_7 :
    pcp019_odBoxOk 29
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_8 :
    pcp019_odBoxOk 29
      ⟨68, 69, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_9 :
    pcp019_odBoxOk 29
      ⟨69, 70, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_10 :
    pcp019_odBoxOk 29
      ⟨70, 71, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_11 :
    pcp019_odBoxOk 29
      ⟨71, 72, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_12 :
    pcp019_odBoxOk 29
      ⟨36, 37, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_13 :
    pcp019_odBoxOk 29
      ⟨37, 38, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_14 :
    pcp019_odBoxOk 29
      ⟨38, 39, 1, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_15 :
    pcp019_odBoxOk 29
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_16 :
    pcp019_odBoxOk 29
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_17 :
    pcp019_odBoxOk 29
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_18 :
    pcp019_odBoxOk 29
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_19 :
    pcp019_odBoxOk 29
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_20 :
    pcp019_odBoxOk 29
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od29_s0_21 :
    pcp019_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨61, 62, 2, 18, 8, 1, false⟩, ⟨62, 63, 2, 17, 6, 1, false⟩,
   ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨64, 65, 2, 16, 6, 1, false⟩, ⟨65, 66, 2, 16, 6, 1, false⟩,
   ⟨66, 67, 2, 15, 6, 1, false⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨68, 69, 2, 14, 6, 1, false⟩,
   ⟨69, 70, 2, 14, 6, 1, false⟩, ⟨70, 71, 2, 13, 6, 1, false⟩, ⟨71, 72, 2, 13, 5, 1, false⟩,
   ⟨36, 37, 1, 12, 7, 1, false⟩, ⟨37, 38, 1, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 6, 1, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp019_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 29 48 1 96 2 60 2 pcp019_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od29_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od29_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 29
        60 2 96 2) :=
  pcp019_oddSeg 29 60 2 (by decide) 96 2 (by decide)
    pcp019_od29_s0_boxes rfl pcp019_od29_s0_ok

theorem pcp019_od30_s0_0 :
    pcp019_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_1 :
    pcp019_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_2 :
    pcp019_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_3 :
    pcp019_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_4 :
    pcp019_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_5 :
    pcp019_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_6 :
    pcp019_odBoxOk 30
      ⟨36, 38, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_7 :
    pcp019_odBoxOk 30
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_8 :
    pcp019_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_9 :
    pcp019_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_10 :
    pcp019_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od30_s0_11 :
    pcp019_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 7, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 8, 1, false⟩, ⟨38, 40, 1, 10, 8, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp019_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 30 48 1 48 1 62 2 pcp019_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od30_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od30_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 30
        62 2 48 1) :=
  pcp019_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp019_od30_s0_boxes rfl pcp019_od30_s0_ok

theorem pcp019_od31_s0_0 :
    pcp019_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_1 :
    pcp019_odBoxOk 31
      ⟨65, 66, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_2 :
    pcp019_odBoxOk 31
      ⟨66, 67, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_3 :
    pcp019_odBoxOk 31
      ⟨67, 68, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_4 :
    pcp019_odBoxOk 31
      ⟨68, 69, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_5 :
    pcp019_odBoxOk 31
      ⟨69, 70, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_6 :
    pcp019_odBoxOk 31
      ⟨70, 71, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_7 :
    pcp019_odBoxOk 31
      ⟨71, 72, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_8 :
    pcp019_odBoxOk 31
      ⟨72, 73, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_9 :
    pcp019_odBoxOk 31
      ⟨73, 74, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_10 :
    pcp019_odBoxOk 31
      ⟨74, 75, 2, 11, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_11 :
    pcp019_odBoxOk 31
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_12 :
    pcp019_odBoxOk 31
      ⟨77, 79, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_13 :
    pcp019_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_14 :
    pcp019_odBoxOk 31
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_15 :
    pcp019_odBoxOk 31
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_16 :
    pcp019_odBoxOk 31
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_17 :
    pcp019_odBoxOk 31
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_18 :
    pcp019_odBoxOk 31
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od31_s0_19 :
    pcp019_odBoxOk 31
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨65, 66, 2, 16, 7, 1, false⟩, ⟨66, 67, 2, 15, 5, 1, false⟩,
   ⟨67, 68, 2, 15, 5, 1, false⟩, ⟨68, 69, 2, 14, 6, 1, false⟩, ⟨69, 70, 2, 14, 6, 1, false⟩,
   ⟨70, 71, 2, 13, 6, 1, false⟩, ⟨71, 72, 2, 13, 6, 1, false⟩, ⟨72, 73, 2, 12, 6, 1, false⟩,
   ⟨73, 74, 2, 12, 6, 1, false⟩, ⟨74, 75, 2, 11, 5, 1, false⟩, ⟨75, 77, 2, 11, 8, 1, false⟩,
   ⟨77, 79, 2, 10, 6, 1, false⟩, ⟨79, 81, 2, 9, 6, 1, false⟩, ⟨81, 83, 2, 8, 7, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 93, 2, 4, 4, 1, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp019_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 31 48 1 96 2 64 2 pcp019_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od31_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od31_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 31
        64 2 96 2) :=
  pcp019_oddSeg 31 64 2 (by decide) 96 2 (by decide)
    pcp019_od31_s0_boxes rfl pcp019_od31_s0_ok

theorem pcp019_od32_s0_0 :
    pcp019_odBoxOk 32
      ⟨66, 67, 2, 15, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_1 :
    pcp019_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_2 :
    pcp019_odBoxOk 32
      ⟨34, 35, 1, 14, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_3 :
    pcp019_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_4 :
    pcp019_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_5 :
    pcp019_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_6 :
    pcp019_odBoxOk 32
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_7 :
    pcp019_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_8 :
    pcp019_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_9 :
    pcp019_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od32_s0_10 :
    pcp019_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 9, 1, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 10, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 8, 1, false⟩,
   ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp019_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 32 48 1 96 2 66 2 pcp019_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od32_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od32_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 32
        66 2 96 2) :=
  pcp019_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp019_od32_s0_boxes rfl pcp019_od32_s0_ok

theorem pcp019_od33_s0_0 :
    pcp019_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_1 :
    pcp019_odBoxOk 33
      ⟨69, 70, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_2 :
    pcp019_odBoxOk 33
      ⟨70, 71, 2, 13, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_3 :
    pcp019_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_4 :
    pcp019_odBoxOk 33
      ⟨73, 75, 2, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_5 :
    pcp019_odBoxOk 33
      ⟨75, 76, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_6 :
    pcp019_odBoxOk 33
      ⟨76, 77, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_7 :
    pcp019_odBoxOk 33
      ⟨77, 78, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_8 :
    pcp019_odBoxOk 33
      ⟨39, 40, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_9 :
    pcp019_odBoxOk 33
      ⟨40, 41, 1, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_10 :
    pcp019_odBoxOk 33
      ⟨41, 42, 1, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_11 :
    pcp019_odBoxOk 33
      ⟨42, 43, 1, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_12 :
    pcp019_odBoxOk 33
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_13 :
    pcp019_odBoxOk 33
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_14 :
    pcp019_odBoxOk 33
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_15 :
    pcp019_odBoxOk 33
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od33_s0_16 :
    pcp019_odBoxOk 33
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp019_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨69, 70, 2, 14, 7, 1, false⟩, ⟨70, 71, 2, 13, 5, 1, false⟩,
   ⟨71, 73, 2, 13, 8, 1, false⟩, ⟨73, 75, 2, 12, 8, 1, false⟩, ⟨75, 76, 2, 11, 6, 1, false⟩,
   ⟨76, 77, 2, 10, 6, 1, false⟩, ⟨77, 78, 2, 10, 6, 1, false⟩, ⟨39, 40, 1, 9, 8, 1, false⟩,
   ⟨40, 41, 1, 8, 6, 1, false⟩, ⟨41, 42, 1, 7, 6, 1, false⟩, ⟨42, 43, 1, 6, 5, 1, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp019_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 33 48 1 48 1 68 2 pcp019_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od33_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od33_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 33
        68 2 48 1) :=
  pcp019_oddSeg 33 68 2 (by decide) 48 1 (by decide)
    pcp019_od33_s0_boxes rfl pcp019_od33_s0_ok

theorem pcp019_od34_s0_0 :
    pcp019_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_1 :
    pcp019_odBoxOk 34
      ⟨71, 72, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_2 :
    pcp019_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_3 :
    pcp019_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_4 :
    pcp019_odBoxOk 34
      ⟨38, 40, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_5 :
    pcp019_odBoxOk 34
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_6 :
    pcp019_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_7 :
    pcp019_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od34_s0_8 :
    pcp019_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 1, true⟩, ⟨71, 72, 2, 13, 8, 0, false⟩, ⟨36, 37, 1, 12, 8, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 9, 1, false⟩, ⟨40, 42, 1, 8, 7, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp019_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 34 48 1 48 1 70 2 pcp019_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od34_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 34
        70 2 48 1) :=
  pcp019_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp019_od34_s0_boxes rfl pcp019_od34_s0_ok

theorem pcp019_od35_s0_0 :
    pcp019_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_1 :
    pcp019_odBoxOk 35
      ⟨73, 74, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_2 :
    pcp019_odBoxOk 35
      ⟨74, 75, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_3 :
    pcp019_odBoxOk 35
      ⟨75, 77, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_4 :
    pcp019_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_5 :
    pcp019_odBoxOk 35
      ⟨79, 81, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_6 :
    pcp019_odBoxOk 35
      ⟨81, 83, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_7 :
    pcp019_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_8 :
    pcp019_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_9 :
    pcp019_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_10 :
    pcp019_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_11 :
    pcp019_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od35_s0_12 :
    pcp019_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 7, 1, false⟩, ⟨74, 75, 2, 11, 7, 0, false⟩,
   ⟨75, 77, 2, 11, 7, 1, false⟩, ⟨77, 79, 2, 10, 7, 1, false⟩, ⟨79, 81, 2, 9, 7, 1, false⟩,
   ⟨81, 83, 2, 8, 7, 1, false⟩, ⟨83, 85, 2, 7, 6, 1, false⟩, ⟨85, 87, 2, 6, 6, 1, false⟩,
   ⟨87, 89, 2, 5, 5, 1, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp019_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 35 48 1 96 2 72 2 pcp019_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od35_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od35_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 35
        72 2 96 2) :=
  pcp019_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp019_od35_s0_boxes rfl pcp019_od35_s0_ok

theorem pcp019_od36_s0_0 :
    pcp019_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_1 :
    pcp019_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_2 :
    pcp019_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_3 :
    pcp019_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_4 :
    pcp019_odBoxOk 36
      ⟨40, 42, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_5 :
    pcp019_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_6 :
    pcp019_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od36_s0_7 :
    pcp019_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 1, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 42, 1, 8, 8, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp019_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 36 48 1 48 1 74 2 pcp019_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od36_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 36
        74 2 48 1) :=
  pcp019_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp019_od36_s0_boxes rfl pcp019_od36_s0_ok

theorem pcp019_od37_s0_0 :
    pcp019_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_1 :
    pcp019_odBoxOk 37
      ⟨77, 78, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_2 :
    pcp019_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_3 :
    pcp019_odBoxOk 37
      ⟨79, 81, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_4 :
    pcp019_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_5 :
    pcp019_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_6 :
    pcp019_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_7 :
    pcp019_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_8 :
    pcp019_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_9 :
    pcp019_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp019_od37_s0_10 :
    pcp019_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp019_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 6, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 7, 1, false⟩, ⟨81, 83, 2, 8, 7, 1, false⟩, ⟨83, 85, 2, 7, 6, 1, false⟩,
   ⟨85, 87, 2, 6, 6, 1, false⟩, ⟨87, 89, 2, 5, 5, 1, false⟩, ⟨89, 91, 2, 4, 4, 1, false⟩,
   ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨93, 96, 2, 2, 2, 1, false⟩]
theorem pcp019_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 37 48 1 96 2 76 2 pcp019_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od37_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 37
        76 2 96 2) :=
  pcp019_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp019_od37_s0_boxes rfl pcp019_od37_s0_ok

theorem pcp019_od38_s0_0 :
    pcp019_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp019_od38_s0_1 :
    pcp019_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od38_s0_2 :
    pcp019_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od38_s0_3 :
    pcp019_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od38_s0_4 :
    pcp019_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od38_s0_5 :
    pcp019_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp019_od38_s0_6 :
    pcp019_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp019_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 3, true⟩, ⟨79, 80, 2, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp019_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp019_pPos pcp019_pNeg pcp019_pPosCol pcp019_pNegCol
      1027 1030 2585 2605 2000 38 48 1 48 1 78 2 pcp019_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp019_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp019_od38_s0 :
    OnRect 1027 1030 2585 2605 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp019_alpha 48 1 38
        78 2 48 1) :=
  pcp019_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp019_od38_s0_boxes rfl pcp019_od38_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
