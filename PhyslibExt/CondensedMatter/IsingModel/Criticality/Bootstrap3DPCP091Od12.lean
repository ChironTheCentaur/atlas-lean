/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP091Core

/-!
# Parent Odd Continuum Chunk 12 for `[517/1000,324/625]x[1281/1000,2571/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp091_od16_s0_0 :
    pcp091_odBoxOk 16
      ⟨34, 35, 2, 31, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_1 :
    pcp091_odBoxOk 16
      ⟨70, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_2 :
    pcp091_odBoxOk 16
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_3 :
    pcp091_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_4 :
    pcp091_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_5 :
    pcp091_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_6 :
    pcp091_odBoxOk 16
      ⟨79, 83, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_7 :
    pcp091_odBoxOk 16
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_8 :
    pcp091_odBoxOk 16
      ⟨87, 91, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_9 :
    pcp091_odBoxOk 16
      ⟨91, 95, 4, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_10 :
    pcp091_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_11 :
    pcp091_odBoxOk 16
      ⟨99, 103, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_12 :
    pcp091_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_13 :
    pcp091_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_14 :
    pcp091_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_15 :
    pcp091_odBoxOk 16
      ⟨115, 123, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_16 :
    pcp091_odBoxOk 16
      ⟨123, 131, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_17 :
    pcp091_odBoxOk 16
      ⟨131, 139, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_18 :
    pcp091_odBoxOk 16
      ⟨139, 147, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_19 :
    pcp091_odBoxOk 16
      ⟨147, 155, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_20 :
    pcp091_odBoxOk 16
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_21 :
    pcp091_odBoxOk 16
      ⟨163, 171, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_22 :
    pcp091_odBoxOk 16
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od16_s0_23 :
    pcp091_odBoxOk 16
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp091_od16_s0_boxes : List OddFastBox :=
  [⟨34, 35, 2, 31, 7, 4, true⟩, ⟨70, 71, 4, 31, 5, 1, false⟩, ⟨71, 73, 4, 31, 6, 1, false⟩,
   ⟨73, 75, 4, 30, 6, 1, false⟩, ⟨75, 77, 4, 30, 6, 1, false⟩, ⟨77, 79, 4, 29, 5, 1, false⟩,
   ⟨79, 83, 4, 29, 8, 1, false⟩, ⟨83, 87, 4, 28, 7, 1, false⟩, ⟨87, 91, 4, 27, 6, 1, false⟩,
   ⟨91, 95, 4, 26, 7, 0, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩, ⟨99, 103, 4, 24, 6, 0, false⟩,
   ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 123, 4, 20, 7, 1, false⟩, ⟨123, 131, 4, 18, 6, 0, false⟩, ⟨131, 139, 4, 16, 6, 0, false⟩,
   ⟨139, 147, 4, 14, 5, 0, false⟩, ⟨147, 155, 4, 12, 5, 0, false⟩, ⟨155, 163, 4, 10, 5, 0, false⟩,
   ⟨163, 171, 4, 8, 4, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩, ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp091_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 16 48 1 192 4 34 2 pcp091_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od16_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od16_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 16
        34 2 192 4) :=
  pcp091_oddSeg 16 34 2 (by decide) 192 4 (by decide)
    pcp091_od16_s0_boxes rfl pcp091_od16_s0_ok

theorem pcp091_od17_s0_0 :
    pcp091_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_1 :
    pcp091_odBoxOk 17
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_2 :
    pcp091_odBoxOk 17
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_3 :
    pcp091_odBoxOk 17
      ⟨39, 40, 2, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_4 :
    pcp091_odBoxOk 17
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_5 :
    pcp091_odBoxOk 17
      ⟨41, 42, 2, 28, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_6 :
    pcp091_odBoxOk 17
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_7 :
    pcp091_odBoxOk 17
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_8 :
    pcp091_odBoxOk 17
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_9 :
    pcp091_odBoxOk 17
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_10 :
    pcp091_odBoxOk 17
      ⟨23, 24, 1, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_11 :
    pcp091_odBoxOk 17
      ⟨24, 25, 1, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_12 :
    pcp091_odBoxOk 17
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_13 :
    pcp091_odBoxOk 17
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_14 :
    pcp091_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_15 :
    pcp091_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_16 :
    pcp091_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_17 :
    pcp091_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_18 :
    pcp091_odBoxOk 17
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_19 :
    pcp091_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_20 :
    pcp091_odBoxOk 17
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_21 :
    pcp091_odBoxOk 17
      ⟨34, 35, 1, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_22 :
    pcp091_odBoxOk 17
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_23 :
    pcp091_odBoxOk 17
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_24 :
    pcp091_odBoxOk 17
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_25 :
    pcp091_odBoxOk 17
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_26 :
    pcp091_odBoxOk 17
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_27 :
    pcp091_odBoxOk 17
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od17_s0_28 :
    pcp091_odBoxOk 17
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp091_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 7, 4, true⟩, ⟨37, 38, 2, 30, 8, 1, false⟩, ⟨38, 39, 2, 29, 6, 1, false⟩,
   ⟨39, 40, 2, 29, 5, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩, ⟨41, 42, 2, 28, 9, 0, false⟩,
   ⟨42, 43, 2, 27, 6, 0, false⟩, ⟨43, 44, 2, 27, 6, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩,
   ⟨45, 46, 2, 26, 5, 0, false⟩, ⟨23, 24, 1, 25, 7, 1, false⟩, ⟨24, 25, 1, 24, 6, 1, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 4, 0, false⟩, ⟨33, 34, 1, 15, 4, 0, false⟩,
   ⟨34, 35, 1, 14, 4, 0, false⟩, ⟨35, 37, 1, 13, 8, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp091_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 17 48 1 96 2 36 2 pcp091_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od17_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od17_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 17
        36 2 96 2) :=
  pcp091_oddSeg 17 36 2 (by decide) 96 2 (by decide)
    pcp091_od17_s0_boxes rfl pcp091_od17_s0_ok

theorem pcp091_od18_s0_0 :
    pcp091_odBoxOk 18
      ⟨38, 39, 2, 29, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_1 :
    pcp091_odBoxOk 18
      ⟨39, 40, 2, 29, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_2 :
    pcp091_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_3 :
    pcp091_odBoxOk 18
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_4 :
    pcp091_odBoxOk 18
      ⟨21, 22, 1, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_5 :
    pcp091_odBoxOk 18
      ⟨22, 23, 1, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_6 :
    pcp091_odBoxOk 18
      ⟨23, 24, 1, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_7 :
    pcp091_odBoxOk 18
      ⟨24, 25, 1, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_8 :
    pcp091_odBoxOk 18
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_9 :
    pcp091_odBoxOk 18
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_10 :
    pcp091_odBoxOk 18
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_11 :
    pcp091_odBoxOk 18
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_12 :
    pcp091_odBoxOk 18
      ⟨29, 31, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_13 :
    pcp091_odBoxOk 18
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_14 :
    pcp091_odBoxOk 18
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_15 :
    pcp091_odBoxOk 18
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_16 :
    pcp091_odBoxOk 18
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_17 :
    pcp091_odBoxOk 18
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_18 :
    pcp091_odBoxOk 18
      ⟨41, 43, 1, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_19 :
    pcp091_odBoxOk 18
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od18_s0_20 :
    pcp091_odBoxOk 18
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp091_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 8, 1, true⟩, ⟨39, 40, 2, 29, 10, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨21, 22, 1, 27, 7, 1, false⟩, ⟨22, 23, 1, 26, 6, 1, false⟩,
   ⟨23, 24, 1, 25, 7, 0, false⟩, ⟨24, 25, 1, 24, 6, 0, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩,
   ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩,
   ⟨29, 31, 1, 19, 7, 1, false⟩, ⟨31, 33, 1, 17, 6, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩,
   ⟨35, 37, 1, 13, 5, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 4, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp091_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 18 48 1 48 1 38 2 pcp091_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od18_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od18_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 18
        38 2 48 1) :=
  pcp091_oddSeg 18 38 2 (by decide) 48 1 (by decide)
    pcp091_od18_s0_boxes rfl pcp091_od18_s0_ok

theorem pcp091_od19_s0_0 :
    pcp091_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_1 :
    pcp091_odBoxOk 19
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_2 :
    pcp091_odBoxOk 19
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_3 :
    pcp091_odBoxOk 19
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_4 :
    pcp091_odBoxOk 19
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_5 :
    pcp091_odBoxOk 19
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_6 :
    pcp091_odBoxOk 19
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_7 :
    pcp091_odBoxOk 19
      ⟨47, 49, 2, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_8 :
    pcp091_odBoxOk 19
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_9 :
    pcp091_odBoxOk 19
      ⟨51, 53, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_10 :
    pcp091_odBoxOk 19
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_11 :
    pcp091_odBoxOk 19
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_12 :
    pcp091_odBoxOk 19
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_13 :
    pcp091_odBoxOk 19
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_14 :
    pcp091_odBoxOk 19
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_15 :
    pcp091_odBoxOk 19
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_16 :
    pcp091_odBoxOk 19
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_17 :
    pcp091_odBoxOk 19
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_18 :
    pcp091_odBoxOk 19
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_19 :
    pcp091_odBoxOk 19
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_20 :
    pcp091_odBoxOk 19
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_21 :
    pcp091_odBoxOk 19
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_22 :
    pcp091_odBoxOk 19
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_23 :
    pcp091_odBoxOk 19
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od19_s0_24 :
    pcp091_odBoxOk 19
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp091_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 3, true⟩, ⟨41, 42, 2, 28, 6, 1, false⟩, ⟨42, 43, 2, 27, 6, 0, false⟩,
   ⟨43, 44, 2, 27, 6, 0, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩, ⟨45, 46, 2, 26, 5, 0, false⟩,
   ⟨46, 47, 2, 25, 5, 0, false⟩, ⟨47, 49, 2, 25, 9, 1, false⟩, ⟨49, 51, 2, 24, 6, 1, false⟩,
   ⟨51, 53, 2, 23, 7, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 4, 0, false⟩, ⟨67, 69, 2, 15, 4, 0, false⟩,
   ⟨69, 71, 2, 14, 4, 0, false⟩, ⟨71, 75, 2, 13, 7, 0, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp091_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 19 48 1 96 2 40 2 pcp091_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od19_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od19_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 19
        40 2 96 2) :=
  pcp091_oddSeg 19 40 2 (by decide) 96 2 (by decide)
    pcp091_od19_s0_boxes rfl pcp091_od19_s0_ok

theorem pcp091_od20_s0_0 :
    pcp091_odBoxOk 20
      ⟨42, 43, 2, 27, 11, 0, true⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_1 :
    pcp091_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_2 :
    pcp091_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_3 :
    pcp091_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_4 :
    pcp091_odBoxOk 20
      ⟨47, 49, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_5 :
    pcp091_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_6 :
    pcp091_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_7 :
    pcp091_odBoxOk 20
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_8 :
    pcp091_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_9 :
    pcp091_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_10 :
    pcp091_odBoxOk 20
      ⟨59, 63, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_11 :
    pcp091_odBoxOk 20
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_12 :
    pcp091_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_13 :
    pcp091_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_14 :
    pcp091_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_15 :
    pcp091_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_16 :
    pcp091_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_17 :
    pcp091_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od20_s0_18 :
    pcp091_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp091_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 11, 0, true⟩, ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 6, 0, false⟩,
   ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 7, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩,
   ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 63, 2, 19, 7, 1, false⟩, ⟨63, 67, 2, 17, 6, 0, false⟩,
   ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp091_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 20 48 1 96 2 42 2 pcp091_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od20_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od20_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 20
        42 2 96 2) :=
  pcp091_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp091_od20_s0_boxes rfl pcp091_od20_s0_ok

theorem pcp091_od21_s0_0 :
    pcp091_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_1 :
    pcp091_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_2 :
    pcp091_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_3 :
    pcp091_odBoxOk 21
      ⟨47, 49, 2, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_4 :
    pcp091_odBoxOk 21
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_5 :
    pcp091_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_6 :
    pcp091_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_7 :
    pcp091_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_8 :
    pcp091_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_9 :
    pcp091_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_10 :
    pcp091_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_11 :
    pcp091_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_12 :
    pcp091_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_13 :
    pcp091_odBoxOk 21
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_14 :
    pcp091_odBoxOk 21
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_15 :
    pcp091_odBoxOk 21
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_16 :
    pcp091_odBoxOk 21
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_17 :
    pcp091_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_18 :
    pcp091_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_19 :
    pcp091_odBoxOk 21
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od21_s0_20 :
    pcp091_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp091_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 3, true⟩, ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩,
   ⟨47, 49, 2, 25, 9, 1, false⟩, ⟨49, 51, 2, 24, 7, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩,
   ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 4, 0, false⟩, ⟨69, 71, 2, 14, 4, 0, false⟩,
   ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp091_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 21 48 1 96 2 44 2 pcp091_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od21_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od21_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 21
        44 2 96 2) :=
  pcp091_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp091_od21_s0_boxes rfl pcp091_od21_s0_ok

theorem pcp091_od22_s0_0 :
    pcp091_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_1 :
    pcp091_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_2 :
    pcp091_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_3 :
    pcp091_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_4 :
    pcp091_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_5 :
    pcp091_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_6 :
    pcp091_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_7 :
    pcp091_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_8 :
    pcp091_odBoxOk 22
      ⟨59, 63, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_9 :
    pcp091_odBoxOk 22
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_10 :
    pcp091_odBoxOk 22
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_11 :
    pcp091_odBoxOk 22
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_12 :
    pcp091_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_13 :
    pcp091_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_14 :
    pcp091_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_15 :
    pcp091_odBoxOk 22
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od22_s0_16 :
    pcp091_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp091_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 0, true⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 6, 0, false⟩,
   ⟨49, 51, 2, 24, 8, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 63, 2, 19, 8, 1, false⟩,
   ⟨63, 67, 2, 17, 7, 0, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp091_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 22 48 1 96 2 46 2 pcp091_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od22_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od22_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 22
        46 2 96 2) :=
  pcp091_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp091_od22_s0_boxes rfl pcp091_od22_s0_ok

theorem pcp091_od23_s0_0 :
    pcp091_odBoxOk 23
      ⟨48, 49, 2, 24, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_1 :
    pcp091_odBoxOk 23
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_2 :
    pcp091_odBoxOk 23
      ⟨25, 26, 1, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_3 :
    pcp091_odBoxOk 23
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_4 :
    pcp091_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_5 :
    pcp091_odBoxOk 23
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_6 :
    pcp091_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_7 :
    pcp091_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_8 :
    pcp091_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_9 :
    pcp091_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_10 :
    pcp091_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_11 :
    pcp091_odBoxOk 23
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_12 :
    pcp091_odBoxOk 23
      ⟨35, 36, 1, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_13 :
    pcp091_odBoxOk 23
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_14 :
    pcp091_odBoxOk 23
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_15 :
    pcp091_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_16 :
    pcp091_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_17 :
    pcp091_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od23_s0_18 :
    pcp091_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp091_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 9, 0, true⟩, ⟨49, 50, 2, 24, 7, 0, false⟩, ⟨25, 26, 1, 23, 9, 1, false⟩,
   ⟨26, 27, 1, 22, 7, 0, false⟩, ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 4, 0, false⟩, ⟨36, 38, 1, 12, 7, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp091_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 23 48 1 48 1 48 2 pcp091_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od23_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od23_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 23
        48 2 48 1) :=
  pcp091_oddSeg 23 48 2 (by decide) 48 1 (by decide)
    pcp091_od23_s0_boxes rfl pcp091_od23_s0_ok

theorem pcp091_od24_s0_0 :
    pcp091_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_1 :
    pcp091_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_2 :
    pcp091_odBoxOk 24
      ⟨26, 27, 1, 22, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_3 :
    pcp091_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_4 :
    pcp091_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_5 :
    pcp091_odBoxOk 24
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_6 :
    pcp091_odBoxOk 24
      ⟨30, 32, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_7 :
    pcp091_odBoxOk 24
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_8 :
    pcp091_odBoxOk 24
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_9 :
    pcp091_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_10 :
    pcp091_odBoxOk 24
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_11 :
    pcp091_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_12 :
    pcp091_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_13 :
    pcp091_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp091_od24_s0_14 :
    pcp091_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp091_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 6, 0, true⟩, ⟨51, 52, 2, 23, 6, 1, false⟩, ⟨26, 27, 1, 22, 9, 1, false⟩,
   ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 32, 1, 18, 8, 1, false⟩, ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp091_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp091_pPos pcp091_pNeg pcp091_pPosCol pcp091_pNegCol
      5170 5184 12810 12855 10000 24 48 1 48 1 50 2 pcp091_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp091_od24_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp091_od24_s0 :
    OnRect 5170 5184 12810 12855 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp091_alpha 48 1 24
        50 2 48 1) :=
  pcp091_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp091_od24_s0_boxes rfl pcp091_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
