/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP118Core

/-!
# Parent Odd Continuum Chunk 12 for `[409/800,64/125]x[1063/800,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp118_od16_s0_0 :
    pcp118_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_1 :
    pcp118_odBoxOk 16
      ⟨69, 70, 4, 31, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_2 :
    pcp118_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_3 :
    pcp118_odBoxOk 16
      ⟨71, 73, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_4 :
    pcp118_odBoxOk 16
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_5 :
    pcp118_odBoxOk 16
      ⟨75, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_6 :
    pcp118_odBoxOk 16
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_7 :
    pcp118_odBoxOk 16
      ⟨79, 83, 4, 29, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_8 :
    pcp118_odBoxOk 16
      ⟨83, 87, 4, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_9 :
    pcp118_odBoxOk 16
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_10 :
    pcp118_odBoxOk 16
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_11 :
    pcp118_odBoxOk 16
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_12 :
    pcp118_odBoxOk 16
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_13 :
    pcp118_odBoxOk 16
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_14 :
    pcp118_odBoxOk 16
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_15 :
    pcp118_odBoxOk 16
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_16 :
    pcp118_odBoxOk 16
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_17 :
    pcp118_odBoxOk 16
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_18 :
    pcp118_odBoxOk 16
      ⟨123, 127, 4, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_19 :
    pcp118_odBoxOk 16
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_20 :
    pcp118_odBoxOk 16
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_21 :
    pcp118_odBoxOk 16
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_22 :
    pcp118_odBoxOk 16
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_23 :
    pcp118_odBoxOk 16
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_24 :
    pcp118_odBoxOk 16
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_25 :
    pcp118_odBoxOk 16
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od16_s0_26 :
    pcp118_odBoxOk 16
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp118_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 9, 0, true⟩, ⟨70, 71, 4, 31, 6, 0, false⟩,
   ⟨71, 73, 4, 31, 7, 1, false⟩, ⟨73, 75, 4, 30, 6, 0, false⟩, ⟨75, 77, 4, 30, 6, 0, false⟩,
   ⟨77, 79, 4, 29, 5, 0, false⟩, ⟨79, 83, 4, 29, 9, 1, false⟩, ⟨83, 87, 4, 28, 7, 0, false⟩,
   ⟨87, 91, 4, 27, 6, 0, false⟩, ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩,
   ⟨99, 103, 4, 24, 5, 0, false⟩, ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩,
   ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 4, 0, false⟩, ⟨127, 135, 4, 17, 7, 0, false⟩, ⟨135, 143, 4, 15, 6, 0, false⟩,
   ⟨143, 151, 4, 13, 5, 0, false⟩, ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩,
   ⟨167, 175, 4, 7, 4, 0, false⟩, ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp118_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 16 48 1 192 4 68 4 pcp118_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od16_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od16_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 16
        68 4 192 4) :=
  pcp118_oddSeg 16 68 4 (by decide) 192 4 (by decide)
    pcp118_od16_s0_boxes rfl pcp118_od16_s0_ok

theorem pcp118_od17_s0_0 :
    pcp118_odBoxOk 17
      ⟨36, 37, 2, 30, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_1 :
    pcp118_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_2 :
    pcp118_odBoxOk 17
      ⟨75, 77, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_3 :
    pcp118_odBoxOk 17
      ⟨77, 79, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_4 :
    pcp118_odBoxOk 17
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_5 :
    pcp118_odBoxOk 17
      ⟨81, 82, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_6 :
    pcp118_odBoxOk 17
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_7 :
    pcp118_odBoxOk 17
      ⟨83, 84, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_8 :
    pcp118_odBoxOk 17
      ⟨42, 43, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_9 :
    pcp118_odBoxOk 17
      ⟨43, 44, 2, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_10 :
    pcp118_odBoxOk 17
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_11 :
    pcp118_odBoxOk 17
      ⟨45, 46, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_12 :
    pcp118_odBoxOk 17
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_13 :
    pcp118_odBoxOk 17
      ⟨47, 48, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_14 :
    pcp118_odBoxOk 17
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_15 :
    pcp118_odBoxOk 17
      ⟨49, 50, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_16 :
    pcp118_odBoxOk 17
      ⟨25, 26, 1, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_17 :
    pcp118_odBoxOk 17
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_18 :
    pcp118_odBoxOk 17
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_19 :
    pcp118_odBoxOk 17
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_20 :
    pcp118_odBoxOk 17
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_21 :
    pcp118_odBoxOk 17
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_22 :
    pcp118_odBoxOk 17
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_23 :
    pcp118_odBoxOk 17
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_24 :
    pcp118_odBoxOk 17
      ⟨33, 34, 1, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_25 :
    pcp118_odBoxOk 17
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_26 :
    pcp118_odBoxOk 17
      ⟨36, 38, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_27 :
    pcp118_odBoxOk 17
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_28 :
    pcp118_odBoxOk 17
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_29 :
    pcp118_odBoxOk 17
      ⟨42, 44, 1, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_30 :
    pcp118_odBoxOk 17
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od17_s0_31 :
    pcp118_odBoxOk 17
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp118_od17_s0_boxes : List OddFastBox :=
  [⟨36, 37, 2, 30, 7, 3, true⟩, ⟨74, 75, 4, 30, 6, 0, false⟩, ⟨75, 77, 4, 30, 8, 1, false⟩,
   ⟨77, 79, 4, 29, 7, 1, false⟩, ⟨79, 81, 4, 29, 8, 1, false⟩, ⟨81, 82, 4, 28, 5, 1, false⟩,
   ⟨82, 83, 4, 28, 5, 1, false⟩, ⟨83, 84, 4, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 8, 1, false⟩,
   ⟨43, 44, 2, 27, 7, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩, ⟨45, 46, 2, 26, 6, 0, false⟩,
   ⟨46, 47, 2, 25, 6, 0, false⟩, ⟨47, 48, 2, 25, 5, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩,
   ⟨49, 50, 2, 24, 5, 0, false⟩, ⟨25, 26, 1, 23, 7, 1, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 4, 0, false⟩, ⟨32, 33, 1, 16, 4, 0, false⟩,
   ⟨33, 34, 1, 15, 4, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 5, 0, false⟩,
   ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 4, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp118_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 17 48 1 48 1 36 2 pcp118_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od17_s0_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od17_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 17
        36 2 48 1) :=
  pcp118_oddSeg 17 36 2 (by decide) 48 1 (by decide)
    pcp118_od17_s0_boxes rfl pcp118_od17_s0_ok

theorem pcp118_od18_s0_0 :
    pcp118_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_1 :
    pcp118_odBoxOk 18
      ⟨77, 79, 4, 29, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_2 :
    pcp118_odBoxOk 18
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_3 :
    pcp118_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_4 :
    pcp118_odBoxOk 18
      ⟨83, 87, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_5 :
    pcp118_odBoxOk 18
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_6 :
    pcp118_odBoxOk 18
      ⟨91, 95, 4, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_7 :
    pcp118_odBoxOk 18
      ⟨95, 99, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_8 :
    pcp118_odBoxOk 18
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_9 :
    pcp118_odBoxOk 18
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_10 :
    pcp118_odBoxOk 18
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_11 :
    pcp118_odBoxOk 18
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_12 :
    pcp118_odBoxOk 18
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_13 :
    pcp118_odBoxOk 18
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_14 :
    pcp118_odBoxOk 18
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_15 :
    pcp118_odBoxOk 18
      ⟨127, 135, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_16 :
    pcp118_odBoxOk 18
      ⟨135, 143, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_17 :
    pcp118_odBoxOk 18
      ⟨143, 151, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_18 :
    pcp118_odBoxOk 18
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_19 :
    pcp118_odBoxOk 18
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_20 :
    pcp118_odBoxOk 18
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_21 :
    pcp118_odBoxOk 18
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od18_s0_22 :
    pcp118_odBoxOk 18
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp118_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 7, 1, true⟩, ⟨77, 79, 4, 29, 8, 1, true⟩, ⟨79, 81, 4, 29, 6, 0, false⟩,
   ⟨81, 83, 4, 28, 6, 0, false⟩, ⟨83, 87, 4, 28, 8, 1, false⟩, ⟨87, 91, 4, 27, 6, 0, false⟩,
   ⟨91, 95, 4, 26, 6, 0, false⟩, ⟨95, 99, 4, 25, 6, 0, false⟩, ⟨99, 103, 4, 24, 5, 0, false⟩,
   ⟨103, 107, 4, 23, 5, 0, false⟩, ⟨107, 111, 4, 22, 5, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩,
   ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩,
   ⟨127, 135, 4, 17, 7, 0, false⟩, ⟨135, 143, 4, 15, 6, 0, false⟩, ⟨143, 151, 4, 13, 6, 0, false⟩,
   ⟨151, 159, 4, 11, 5, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp118_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 18 48 1 192 4 76 4 pcp118_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od18_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od18_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 18
        76 4 192 4) :=
  pcp118_oddSeg 18 76 4 (by decide) 192 4 (by decide)
    pcp118_od18_s0_boxes rfl pcp118_od18_s0_ok

theorem pcp118_od19_s0_0 :
    pcp118_odBoxOk 19
      ⟨40, 41, 2, 28, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_1 :
    pcp118_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_2 :
    pcp118_odBoxOk 19
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_3 :
    pcp118_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_4 :
    pcp118_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_5 :
    pcp118_odBoxOk 19
      ⟨89, 91, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_6 :
    pcp118_odBoxOk 19
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_7 :
    pcp118_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_8 :
    pcp118_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_9 :
    pcp118_odBoxOk 19
      ⟨97, 99, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_10 :
    pcp118_odBoxOk 19
      ⟨99, 101, 4, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_11 :
    pcp118_odBoxOk 19
      ⟨101, 103, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_12 :
    pcp118_odBoxOk 19
      ⟨103, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_13 :
    pcp118_odBoxOk 19
      ⟨105, 107, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_14 :
    pcp118_odBoxOk 19
      ⟨107, 111, 4, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_15 :
    pcp118_odBoxOk 19
      ⟨111, 115, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_16 :
    pcp118_odBoxOk 19
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_17 :
    pcp118_odBoxOk 19
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_18 :
    pcp118_odBoxOk 19
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_19 :
    pcp118_odBoxOk 19
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_20 :
    pcp118_odBoxOk 19
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_21 :
    pcp118_odBoxOk 19
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_22 :
    pcp118_odBoxOk 19
      ⟨139, 147, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_23 :
    pcp118_odBoxOk 19
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_24 :
    pcp118_odBoxOk 19
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_25 :
    pcp118_odBoxOk 19
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_26 :
    pcp118_odBoxOk 19
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_27 :
    pcp118_odBoxOk 19
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od19_s0_28 :
    pcp118_odBoxOk 19
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp118_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 7, 0, true⟩, ⟨82, 83, 4, 28, 5, 0, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 7, 1, false⟩,
   ⟨91, 93, 4, 26, 7, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 99, 4, 24, 7, 0, false⟩, ⟨99, 101, 4, 24, 6, 0, false⟩, ⟨101, 103, 4, 23, 5, 0, false⟩,
   ⟨103, 105, 4, 23, 5, 0, false⟩, ⟨105, 107, 4, 22, 5, 0, false⟩, ⟨107, 111, 4, 22, 8, 0, false⟩,
   ⟨111, 115, 4, 21, 6, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩, ⟨119, 123, 4, 19, 5, 0, false⟩,
   ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 4, 0, false⟩,
   ⟨135, 139, 4, 15, 4, 0, false⟩, ⟨139, 147, 4, 14, 7, 0, false⟩, ⟨147, 155, 4, 12, 6, 0, false⟩,
   ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩, ⟨171, 179, 4, 6, 4, 0, false⟩,
   ⟨358, 371, 8, 4, 3, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp118_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 19 48 1 384 8 40 2 pcp118_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od19_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od19_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 19
        40 2 384 8) :=
  pcp118_oddSeg 19 40 2 (by decide) 384 8 (by decide)
    pcp118_od19_s0_boxes rfl pcp118_od19_s0_ok

theorem pcp118_od20_s0_0 :
    pcp118_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_1 :
    pcp118_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_2 :
    pcp118_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_3 :
    pcp118_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_4 :
    pcp118_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_5 :
    pcp118_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_6 :
    pcp118_odBoxOk 20
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_7 :
    pcp118_odBoxOk 20
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_8 :
    pcp118_odBoxOk 20
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_9 :
    pcp118_odBoxOk 20
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_10 :
    pcp118_odBoxOk 20
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_11 :
    pcp118_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_12 :
    pcp118_odBoxOk 20
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_13 :
    pcp118_odBoxOk 20
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_14 :
    pcp118_odBoxOk 20
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_15 :
    pcp118_odBoxOk 20
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_16 :
    pcp118_odBoxOk 20
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_17 :
    pcp118_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_18 :
    pcp118_odBoxOk 20
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od20_s0_19 :
    pcp118_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp118_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨43, 44, 2, 27, 9, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩,
   ⟨45, 47, 2, 26, 7, 0, false⟩, ⟨47, 49, 2, 25, 6, 0, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩,
   ⟨51, 53, 2, 23, 5, 0, false⟩, ⟨53, 55, 2, 22, 5, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 67, 2, 17, 7, 0, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp118_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 20 48 1 96 2 42 2 pcp118_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od20_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od20_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 20
        42 2 96 2) :=
  pcp118_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp118_od20_s0_boxes rfl pcp118_od20_s0_ok

theorem pcp118_od21_s0_0 :
    pcp118_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_1 :
    pcp118_odBoxOk 21
      ⟨45, 46, 2, 26, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_2 :
    pcp118_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_3 :
    pcp118_odBoxOk 21
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_4 :
    pcp118_odBoxOk 21
      ⟨48, 49, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_5 :
    pcp118_odBoxOk 21
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_6 :
    pcp118_odBoxOk 21
      ⟨50, 51, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_7 :
    pcp118_odBoxOk 21
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_8 :
    pcp118_odBoxOk 21
      ⟨52, 53, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_9 :
    pcp118_odBoxOk 21
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_10 :
    pcp118_odBoxOk 21
      ⟨54, 55, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_11 :
    pcp118_odBoxOk 21
      ⟨55, 56, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_12 :
    pcp118_odBoxOk 21
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_13 :
    pcp118_odBoxOk 21
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_14 :
    pcp118_odBoxOk 21
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_15 :
    pcp118_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_16 :
    pcp118_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_17 :
    pcp118_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_18 :
    pcp118_odBoxOk 21
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_19 :
    pcp118_odBoxOk 21
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_20 :
    pcp118_odBoxOk 21
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_21 :
    pcp118_odBoxOk 21
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_22 :
    pcp118_odBoxOk 21
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_23 :
    pcp118_odBoxOk 21
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_24 :
    pcp118_odBoxOk 21
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_25 :
    pcp118_odBoxOk 21
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od21_s0_26 :
    pcp118_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp118_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 0, true⟩, ⟨45, 46, 2, 26, 11, 1, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 48, 2, 25, 7, 0, false⟩, ⟨48, 49, 2, 24, 8, 0, false⟩, ⟨49, 50, 2, 24, 6, 1, false⟩,
   ⟨50, 51, 2, 23, 6, 1, false⟩, ⟨51, 52, 2, 23, 6, 1, false⟩, ⟨52, 53, 2, 22, 7, 0, false⟩,
   ⟨53, 54, 2, 22, 6, 0, false⟩, ⟨54, 55, 2, 21, 5, 0, false⟩, ⟨55, 56, 2, 21, 5, 0, false⟩,
   ⟨56, 57, 2, 20, 5, 0, false⟩, ⟨57, 59, 2, 20, 7, 1, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 4, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩,
   ⟨73, 77, 2, 12, 6, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp118_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 21 48 1 192 4 44 2 pcp118_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od21_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od21_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 21
        44 2 192 4) :=
  pcp118_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp118_od21_s0_boxes rfl pcp118_od21_s0_ok

theorem pcp118_od22_s0_0 :
    pcp118_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_1 :
    pcp118_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_2 :
    pcp118_odBoxOk 22
      ⟨24, 25, 1, 24, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_3 :
    pcp118_odBoxOk 22
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_4 :
    pcp118_odBoxOk 22
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_5 :
    pcp118_odBoxOk 22
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_6 :
    pcp118_odBoxOk 22
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_7 :
    pcp118_odBoxOk 22
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_8 :
    pcp118_odBoxOk 22
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_9 :
    pcp118_odBoxOk 22
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_10 :
    pcp118_odBoxOk 22
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_11 :
    pcp118_odBoxOk 22
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_12 :
    pcp118_odBoxOk 22
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_13 :
    pcp118_odBoxOk 22
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_14 :
    pcp118_odBoxOk 22
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_15 :
    pcp118_odBoxOk 22
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od22_s0_16 :
    pcp118_odBoxOk 22
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp118_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 3, true⟩, ⟨47, 48, 2, 25, 7, 0, false⟩, ⟨24, 25, 1, 24, 11, 0, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 33, 1, 17, 7, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩,
   ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp118_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 22 48 1 48 1 46 2 pcp118_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od22_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od22_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 22
        46 2 48 1) :=
  pcp118_oddSeg 22 46 2 (by decide) 48 1 (by decide)
    pcp118_od22_s0_boxes rfl pcp118_od22_s0_ok

theorem pcp118_od23_s0_0 :
    pcp118_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_1 :
    pcp118_odBoxOk 23
      ⟨49, 50, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_2 :
    pcp118_odBoxOk 23
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_3 :
    pcp118_odBoxOk 23
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_4 :
    pcp118_odBoxOk 23
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_5 :
    pcp118_odBoxOk 23
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_6 :
    pcp118_odBoxOk 23
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_7 :
    pcp118_odBoxOk 23
      ⟨55, 56, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_8 :
    pcp118_odBoxOk 23
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_9 :
    pcp118_odBoxOk 23
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_10 :
    pcp118_odBoxOk 23
      ⟨58, 59, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_11 :
    pcp118_odBoxOk 23
      ⟨59, 60, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_12 :
    pcp118_odBoxOk 23
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_13 :
    pcp118_odBoxOk 23
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_14 :
    pcp118_odBoxOk 23
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_15 :
    pcp118_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_16 :
    pcp118_odBoxOk 23
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_17 :
    pcp118_odBoxOk 23
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_18 :
    pcp118_odBoxOk 23
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_19 :
    pcp118_odBoxOk 23
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_20 :
    pcp118_odBoxOk 23
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_21 :
    pcp118_odBoxOk 23
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_22 :
    pcp118_odBoxOk 23
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_23 :
    pcp118_odBoxOk 23
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od23_s0_24 :
    pcp118_odBoxOk 23
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp118_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 6, 0, true⟩, ⟨49, 50, 2, 24, 8, 1, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩,
   ⟨51, 52, 2, 23, 6, 0, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩, ⟨53, 54, 2, 22, 6, 0, false⟩,
   ⟨54, 55, 2, 21, 7, 0, false⟩, ⟨55, 56, 2, 21, 7, 0, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨58, 59, 2, 19, 5, 0, false⟩, ⟨59, 60, 2, 19, 5, 0, false⟩,
   ⟨30, 31, 1, 18, 7, 1, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 8, 1, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp118_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 23 48 1 96 2 48 2 pcp118_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od23_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od23_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 23
        48 2 96 2) :=
  pcp118_oddSeg 23 48 2 (by decide) 96 2 (by decide)
    pcp118_od23_s0_boxes rfl pcp118_od23_s0_ok

theorem pcp118_od24_s0_0 :
    pcp118_odBoxOk 24
      ⟨50, 51, 2, 23, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_1 :
    pcp118_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_2 :
    pcp118_odBoxOk 24
      ⟨26, 27, 1, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_3 :
    pcp118_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_4 :
    pcp118_odBoxOk 24
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_5 :
    pcp118_odBoxOk 24
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_6 :
    pcp118_odBoxOk 24
      ⟨30, 32, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_7 :
    pcp118_odBoxOk 24
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_8 :
    pcp118_odBoxOk 24
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_9 :
    pcp118_odBoxOk 24
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_10 :
    pcp118_odBoxOk 24
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_11 :
    pcp118_odBoxOk 24
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_12 :
    pcp118_odBoxOk 24
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_13 :
    pcp118_odBoxOk 24
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp118_od24_s0_14 :
    pcp118_odBoxOk 24
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp118_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 8, 0, true⟩, ⟨51, 52, 2, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 8, 0, false⟩,
   ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩,
   ⟨30, 32, 1, 18, 8, 0, false⟩, ⟨32, 34, 1, 16, 7, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp118_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp118_pPos pcp118_pNeg pcp118_pPosCol pcp118_pNegCol
      2045 2048 5315 5320 4000 24 48 1 48 1 50 2 pcp118_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp118_od24_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp118_od24_s0 :
    OnRect 2045 2048 5315 5320 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp118_alpha 48 1 24
        50 2 48 1) :=
  pcp118_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp118_od24_s0_boxes rfl pcp118_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
