/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP132Core

/-!
# Parent Odd Continuum Chunk 13 for `[64/125,1027/2000]x[2169/1600,543/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp132_od16_s0_0 :
    pcp132_odBoxOk 16
      ⟨68, 69, 4, 31, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_1 :
    pcp132_odBoxOk 16
      ⟨69, 70, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_2 :
    pcp132_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_3 :
    pcp132_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_4 :
    pcp132_odBoxOk 16
      ⟨72, 73, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_5 :
    pcp132_odBoxOk 16
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_6 :
    pcp132_odBoxOk 16
      ⟨37, 38, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_7 :
    pcp132_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_8 :
    pcp132_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_9 :
    pcp132_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_10 :
    pcp132_odBoxOk 16
      ⟨41, 42, 2, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_11 :
    pcp132_odBoxOk 16
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_12 :
    pcp132_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_13 :
    pcp132_odBoxOk 16
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_14 :
    pcp132_odBoxOk 16
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_15 :
    pcp132_odBoxOk 16
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_16 :
    pcp132_odBoxOk 16
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_17 :
    pcp132_odBoxOk 16
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_18 :
    pcp132_odBoxOk 16
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_19 :
    pcp132_odBoxOk 16
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_20 :
    pcp132_odBoxOk 16
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_21 :
    pcp132_odBoxOk 16
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_22 :
    pcp132_odBoxOk 16
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_23 :
    pcp132_odBoxOk 16
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_24 :
    pcp132_odBoxOk 16
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_25 :
    pcp132_odBoxOk 16
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_26 :
    pcp132_odBoxOk 16
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_27 :
    pcp132_odBoxOk 16
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_28 :
    pcp132_odBoxOk 16
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_29 :
    pcp132_odBoxOk 16
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_30 :
    pcp132_odBoxOk 16
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_31 :
    pcp132_odBoxOk 16
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_32 :
    pcp132_odBoxOk 16
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_33 :
    pcp132_odBoxOk 16
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_34 :
    pcp132_odBoxOk 16
      ⟨81, 83, 2, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_35 :
    pcp132_odBoxOk 16
      ⟨83, 85, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_36 :
    pcp132_odBoxOk 16
      ⟨85, 87, 2, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_37 :
    pcp132_odBoxOk 16
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_38 :
    pcp132_odBoxOk 16
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od16_s0_39 :
    pcp132_odBoxOk 16
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp132_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 9, 1, true⟩, ⟨69, 70, 4, 31, 7, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨72, 73, 4, 30, 5, 1, false⟩, ⟨73, 74, 4, 30, 5, 1, false⟩,
   ⟨37, 38, 2, 30, 7, 1, false⟩, ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩,
   ⟨40, 41, 2, 28, 5, 1, false⟩, ⟨41, 42, 2, 28, 6, 0, false⟩, ⟨42, 43, 2, 27, 6, 0, false⟩,
   ⟨43, 44, 2, 27, 5, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩,
   ⟨46, 47, 2, 25, 5, 0, false⟩, ⟨47, 48, 2, 25, 5, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩,
   ⟨49, 51, 2, 24, 7, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 4, 0, false⟩, ⟨81, 83, 2, 8, 4, 0, false⟩, ⟨83, 85, 2, 7, 4, 0, false⟩,
   ⟨85, 87, 2, 6, 4, 0, false⟩, ⟨87, 89, 2, 5, 4, 0, false⟩, ⟨89, 93, 2, 4, 4, 1, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp132_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 16 48 1 96 2 68 4 pcp132_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od16_s0_39 <|
  checkOddSegFast_nil (by decide)

theorem pcp132_od16_s0 :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp132_alpha 48 1 16
        68 4 96 2) :=
  pcp132_oddSeg 16 68 4 (by decide) 96 2 (by decide)
    pcp132_od16_s0_boxes rfl pcp132_od16_s0_ok

theorem pcp132_od17_s0_0 :
    pcp132_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_1 :
    pcp132_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_2 :
    pcp132_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_3 :
    pcp132_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_4 :
    pcp132_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_5 :
    pcp132_odBoxOk 17
      ⟨77, 78, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_6 :
    pcp132_odBoxOk 17
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_7 :
    pcp132_odBoxOk 17
      ⟨40, 41, 2, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_8 :
    pcp132_odBoxOk 17
      ⟨41, 42, 2, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_9 :
    pcp132_odBoxOk 17
      ⟨42, 43, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_10 :
    pcp132_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_11 :
    pcp132_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_12 :
    pcp132_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_13 :
    pcp132_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_14 :
    pcp132_odBoxOk 17
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_15 :
    pcp132_odBoxOk 17
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_16 :
    pcp132_odBoxOk 17
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_17 :
    pcp132_odBoxOk 17
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_18 :
    pcp132_odBoxOk 17
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_19 :
    pcp132_odBoxOk 17
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_20 :
    pcp132_odBoxOk 17
      ⟨53, 54, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_21 :
    pcp132_odBoxOk 17
      ⟨27, 28, 1, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_22 :
    pcp132_odBoxOk 17
      ⟨28, 29, 1, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_23 :
    pcp132_odBoxOk 17
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_24 :
    pcp132_odBoxOk 17
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_25 :
    pcp132_odBoxOk 17
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_26 :
    pcp132_odBoxOk 17
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_27 :
    pcp132_odBoxOk 17
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_28 :
    pcp132_odBoxOk 17
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_29 :
    pcp132_odBoxOk 17
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_30 :
    pcp132_odBoxOk 17
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_31 :
    pcp132_odBoxOk 17
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_32 :
    pcp132_odBoxOk 17
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_33 :
    pcp132_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_34 :
    pcp132_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_35 :
    pcp132_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od17_s0_36 :
    pcp132_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp132_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 78, 4, 29, 6, 1, false⟩,
   ⟨39, 40, 2, 29, 10, 1, false⟩, ⟨40, 41, 2, 28, 8, 1, false⟩, ⟨41, 42, 2, 28, 7, 1, false⟩,
   ⟨42, 43, 2, 27, 7, 1, false⟩, ⟨43, 44, 2, 27, 7, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 7, 0, false⟩, ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩,
   ⟨51, 52, 2, 23, 6, 0, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩, ⟨53, 54, 2, 22, 5, 0, false⟩,
   ⟨27, 28, 1, 21, 8, 1, false⟩, ⟨28, 29, 1, 20, 6, 1, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩,
   ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 8, 1, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp132_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 17 48 1 96 2 72 4 pcp132_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od17_s0_36 <|
  checkOddSegFast_nil (by decide)

theorem pcp132_od17_s0 :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp132_alpha 48 1 17
        72 4 96 2) :=
  pcp132_oddSeg 17 72 4 (by decide) 96 2 (by decide)
    pcp132_od17_s0_boxes rfl pcp132_od17_s0_ok

theorem pcp132_od18_s0_0 :
    pcp132_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_1 :
    pcp132_odBoxOk 18
      ⟨77, 78, 4, 29, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_2 :
    pcp132_odBoxOk 18
      ⟨78, 79, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_3 :
    pcp132_odBoxOk 18
      ⟨79, 81, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_4 :
    pcp132_odBoxOk 18
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_5 :
    pcp132_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_6 :
    pcp132_odBoxOk 18
      ⟨85, 87, 4, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_7 :
    pcp132_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_8 :
    pcp132_odBoxOk 18
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_9 :
    pcp132_odBoxOk 18
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_10 :
    pcp132_odBoxOk 18
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_11 :
    pcp132_odBoxOk 18
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_12 :
    pcp132_odBoxOk 18
      ⟨97, 101, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_13 :
    pcp132_odBoxOk 18
      ⟨101, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_14 :
    pcp132_odBoxOk 18
      ⟨105, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_15 :
    pcp132_odBoxOk 18
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_16 :
    pcp132_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_17 :
    pcp132_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_18 :
    pcp132_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_19 :
    pcp132_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_20 :
    pcp132_odBoxOk 18
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_21 :
    pcp132_odBoxOk 18
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_22 :
    pcp132_odBoxOk 18
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_23 :
    pcp132_odBoxOk 18
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_24 :
    pcp132_odBoxOk 18
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_25 :
    pcp132_odBoxOk 18
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_26 :
    pcp132_odBoxOk 18
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_27 :
    pcp132_odBoxOk 18
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_28 :
    pcp132_odBoxOk 18
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_29 :
    pcp132_odBoxOk 18
      ⟨165, 169, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_30 :
    pcp132_odBoxOk 18
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_31 :
    pcp132_odBoxOk 18
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_32 :
    pcp132_odBoxOk 18
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od18_s0_33 :
    pcp132_odBoxOk 18
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp132_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 7, 1, true⟩, ⟨77, 78, 4, 29, 6, 1, true⟩, ⟨78, 79, 4, 29, 6, 1, false⟩,
   ⟨79, 81, 4, 29, 9, 1, false⟩, ⟨81, 83, 4, 28, 7, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 7, 0, false⟩, ⟨87, 89, 4, 27, 6, 0, false⟩, ⟨89, 91, 4, 26, 5, 0, false⟩,
   ⟨91, 93, 4, 26, 5, 0, false⟩, ⟨93, 95, 4, 25, 5, 0, false⟩, ⟨95, 97, 4, 25, 5, 0, false⟩,
   ⟨97, 101, 4, 24, 8, 1, false⟩, ⟨101, 105, 4, 23, 6, 1, false⟩, ⟨105, 109, 4, 22, 6, 0, false⟩,
   ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 137, 4, 15, 5, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩,
   ⟨157, 161, 4, 9, 4, 0, false⟩, ⟨161, 165, 4, 8, 4, 0, false⟩, ⟨165, 169, 4, 7, 4, 0, false⟩,
   ⟨169, 173, 4, 6, 4, 0, false⟩, ⟨173, 181, 4, 5, 5, 1, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩,
   ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp132_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 18 48 1 384 8 76 4 pcp132_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od18_s0_33 <|
  checkOddSegFast_nil (by decide)

theorem pcp132_od18_s0 :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp132_alpha 48 1 18
        76 4 384 8) :=
  pcp132_oddSeg 18 76 4 (by decide) 384 8 (by decide)
    pcp132_od18_s0_boxes rfl pcp132_od18_s0_ok

theorem pcp132_od19_s0_0 :
    pcp132_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_1 :
    pcp132_odBoxOk 19
      ⟨82, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_2 :
    pcp132_odBoxOk 19
      ⟨83, 84, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_3 :
    pcp132_odBoxOk 19
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_4 :
    pcp132_odBoxOk 19
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_5 :
    pcp132_odBoxOk 19
      ⟨44, 45, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_6 :
    pcp132_odBoxOk 19
      ⟨45, 46, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_7 :
    pcp132_odBoxOk 19
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_8 :
    pcp132_odBoxOk 19
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_9 :
    pcp132_odBoxOk 19
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_10 :
    pcp132_odBoxOk 19
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_11 :
    pcp132_odBoxOk 19
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_12 :
    pcp132_odBoxOk 19
      ⟨51, 52, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_13 :
    pcp132_odBoxOk 19
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_14 :
    pcp132_odBoxOk 19
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_15 :
    pcp132_odBoxOk 19
      ⟨54, 55, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_16 :
    pcp132_odBoxOk 19
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_17 :
    pcp132_odBoxOk 19
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_18 :
    pcp132_odBoxOk 19
      ⟨57, 59, 2, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_19 :
    pcp132_odBoxOk 19
      ⟨59, 61, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_20 :
    pcp132_odBoxOk 19
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_21 :
    pcp132_odBoxOk 19
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_22 :
    pcp132_odBoxOk 19
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_23 :
    pcp132_odBoxOk 19
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_24 :
    pcp132_odBoxOk 19
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_25 :
    pcp132_odBoxOk 19
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_26 :
    pcp132_odBoxOk 19
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_27 :
    pcp132_odBoxOk 19
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_28 :
    pcp132_odBoxOk 19
      ⟨77, 81, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_29 :
    pcp132_odBoxOk 19
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_30 :
    pcp132_odBoxOk 19
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_31 :
    pcp132_odBoxOk 19
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp132_od19_s0_32 :
    pcp132_odBoxOk 19
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp132_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 1, true⟩, ⟨82, 83, 4, 28, 6, 1, false⟩, ⟨83, 84, 4, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 8, 1, false⟩, ⟨43, 44, 2, 27, 7, 1, false⟩, ⟨44, 45, 2, 26, 7, 1, false⟩,
   ⟨45, 46, 2, 26, 7, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 6, 1, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 6, 1, false⟩,
   ⟨51, 52, 2, 23, 8, 0, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩, ⟨53, 54, 2, 22, 6, 0, false⟩,
   ⟨54, 55, 2, 21, 6, 0, false⟩, ⟨55, 56, 2, 21, 6, 0, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 8, 1, false⟩, ⟨59, 61, 2, 19, 6, 1, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩, ⟨67, 69, 2, 15, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 81, 2, 10, 7, 1, false⟩, ⟨81, 85, 2, 8, 6, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp132_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp132_pPos pcp132_pNeg pcp132_pPosCol pcp132_pNegCol
      4096 4108 10845 10860 8000 19 48 1 192 4 40 2 pcp132_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp132_od19_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp132_od19_s0 :
    OnRect 4096 4108 10845 10860 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp132_alpha 48 1 19
        40 2 192 4) :=
  pcp132_oddSeg 19 40 2 (by decide) 192 4 (by decide)
    pcp132_od19_s0_boxes rfl pcp132_od19_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
