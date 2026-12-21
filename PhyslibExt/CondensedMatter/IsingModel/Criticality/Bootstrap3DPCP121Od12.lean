/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP121Core

/-!
# Parent Odd Continuum Chunk 12 for `[2057/4000,103/200]x[1089/800,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp121_od15_s0_0 :
    pcp121_odBoxOk 15
      ⟨64, 65, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_1 :
    pcp121_odBoxOk 15
      ⟨65, 66, 4, 32, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_2 :
    pcp121_odBoxOk 15
      ⟨66, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_3 :
    pcp121_odBoxOk 15
      ⟨67, 68, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_4 :
    pcp121_odBoxOk 15
      ⟨68, 69, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_5 :
    pcp121_odBoxOk 15
      ⟨69, 70, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_6 :
    pcp121_odBoxOk 15
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_7 :
    pcp121_odBoxOk 15
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_8 :
    pcp121_odBoxOk 15
      ⟨72, 73, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_9 :
    pcp121_odBoxOk 15
      ⟨73, 74, 4, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_10 :
    pcp121_odBoxOk 15
      ⟨37, 38, 2, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_11 :
    pcp121_odBoxOk 15
      ⟨38, 39, 2, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_12 :
    pcp121_odBoxOk 15
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_13 :
    pcp121_odBoxOk 15
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_14 :
    pcp121_odBoxOk 15
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_15 :
    pcp121_odBoxOk 15
      ⟨42, 43, 2, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_16 :
    pcp121_odBoxOk 15
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_17 :
    pcp121_odBoxOk 15
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_18 :
    pcp121_odBoxOk 15
      ⟨45, 46, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_19 :
    pcp121_odBoxOk 15
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_20 :
    pcp121_odBoxOk 15
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_21 :
    pcp121_odBoxOk 15
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_22 :
    pcp121_odBoxOk 15
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_23 :
    pcp121_odBoxOk 15
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_24 :
    pcp121_odBoxOk 15
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_25 :
    pcp121_odBoxOk 15
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_26 :
    pcp121_odBoxOk 15
      ⟨30, 31, 1, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_27 :
    pcp121_odBoxOk 15
      ⟨31, 32, 1, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_28 :
    pcp121_odBoxOk 15
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_29 :
    pcp121_odBoxOk 15
      ⟨33, 35, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_30 :
    pcp121_odBoxOk 15
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_31 :
    pcp121_odBoxOk 15
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_32 :
    pcp121_odBoxOk 15
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_33 :
    pcp121_odBoxOk 15
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_34 :
    pcp121_odBoxOk 15
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od15_s0_35 :
    pcp121_odBoxOk 15
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od15_s0_boxes : List OddFastBox :=
  [⟨64, 65, 4, 32, 6, 1, true⟩, ⟨65, 66, 4, 32, 6, 1, true⟩, ⟨66, 67, 4, 32, 7, 1, false⟩,
   ⟨67, 68, 4, 32, 6, 1, false⟩, ⟨68, 69, 4, 31, 6, 1, false⟩, ⟨69, 70, 4, 31, 6, 1, false⟩,
   ⟨70, 71, 4, 31, 6, 1, false⟩, ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨72, 73, 4, 30, 6, 1, false⟩,
   ⟨73, 74, 4, 30, 5, 1, false⟩, ⟨37, 38, 2, 30, 8, 1, false⟩, ⟨38, 39, 2, 29, 7, 1, false⟩,
   ⟨39, 40, 2, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩, ⟨41, 42, 2, 28, 6, 1, false⟩,
   ⟨42, 43, 2, 27, 7, 0, false⟩, ⟨43, 44, 2, 27, 6, 0, false⟩, ⟨44, 45, 2, 26, 5, 0, false⟩,
   ⟨45, 46, 2, 26, 5, 0, false⟩, ⟨23, 24, 1, 25, 8, 1, false⟩, ⟨24, 25, 1, 24, 7, 0, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 4, 0, false⟩,
   ⟨31, 32, 1, 17, 4, 0, false⟩, ⟨32, 33, 1, 16, 4, 0, false⟩, ⟨33, 35, 1, 15, 7, 0, false⟩,
   ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp121_od15_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 15 48 1 48 1 64 4 pcp121_od15_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od15_s0_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od15_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 15
        64 4 48 1) :=
  pcp121_oddSeg 15 64 4 (by decide) 48 1 (by decide)
    pcp121_od15_s0_boxes rfl pcp121_od15_s0_ok

theorem pcp121_od16_s0_0 :
    pcp121_odBoxOk 16
      ⟨68, 69, 4, 31, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_1 :
    pcp121_odBoxOk 16
      ⟨69, 70, 4, 31, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_2 :
    pcp121_odBoxOk 16
      ⟨70, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_3 :
    pcp121_odBoxOk 16
      ⟨71, 72, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_4 :
    pcp121_odBoxOk 16
      ⟨36, 37, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_5 :
    pcp121_odBoxOk 16
      ⟨37, 38, 2, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_6 :
    pcp121_odBoxOk 16
      ⟨38, 39, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_7 :
    pcp121_odBoxOk 16
      ⟨39, 40, 2, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_8 :
    pcp121_odBoxOk 16
      ⟨40, 41, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_9 :
    pcp121_odBoxOk 16
      ⟨41, 42, 2, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_10 :
    pcp121_odBoxOk 16
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_11 :
    pcp121_odBoxOk 16
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_12 :
    pcp121_odBoxOk 16
      ⟨22, 23, 1, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_13 :
    pcp121_odBoxOk 16
      ⟨23, 24, 1, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_14 :
    pcp121_odBoxOk 16
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_15 :
    pcp121_odBoxOk 16
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_16 :
    pcp121_odBoxOk 16
      ⟨26, 27, 1, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_17 :
    pcp121_odBoxOk 16
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_18 :
    pcp121_odBoxOk 16
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_19 :
    pcp121_odBoxOk 16
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_20 :
    pcp121_odBoxOk 16
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_21 :
    pcp121_odBoxOk 16
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_22 :
    pcp121_odBoxOk 16
      ⟨32, 33, 1, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_23 :
    pcp121_odBoxOk 16
      ⟨33, 35, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_24 :
    pcp121_odBoxOk 16
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_25 :
    pcp121_odBoxOk 16
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_26 :
    pcp121_odBoxOk 16
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_27 :
    pcp121_odBoxOk 16
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_28 :
    pcp121_odBoxOk 16
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od16_s0_29 :
    pcp121_odBoxOk 16
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od16_s0_boxes : List OddFastBox :=
  [⟨68, 69, 4, 31, 7, 1, true⟩, ⟨69, 70, 4, 31, 6, 1, true⟩, ⟨70, 71, 4, 31, 6, 1, false⟩,
   ⟨71, 72, 4, 31, 6, 1, false⟩, ⟨36, 37, 2, 30, 7, 1, false⟩, ⟨37, 38, 2, 30, 6, 1, false⟩,
   ⟨38, 39, 2, 29, 6, 1, false⟩, ⟨39, 40, 2, 29, 6, 1, false⟩, ⟨40, 41, 2, 28, 5, 1, false⟩,
   ⟨41, 42, 2, 28, 5, 1, false⟩, ⟨42, 43, 2, 27, 6, 0, false⟩, ⟨43, 44, 2, 27, 5, 0, false⟩,
   ⟨22, 23, 1, 26, 7, 1, false⟩, ⟨23, 24, 1, 25, 6, 1, false⟩, ⟨24, 25, 1, 24, 7, 0, false⟩,
   ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 5, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 4, 0, false⟩, ⟨33, 35, 1, 15, 7, 1, false⟩,
   ⟨35, 37, 1, 13, 6, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp121_od16_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 16 48 1 48 1 68 4 pcp121_od16_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od16_s0_29 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od16_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 16
        68 4 48 1) :=
  pcp121_oddSeg 16 68 4 (by decide) 48 1 (by decide)
    pcp121_od16_s0_boxes rfl pcp121_od16_s0_ok

theorem pcp121_od17_s0_0 :
    pcp121_odBoxOk 17
      ⟨72, 73, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_1 :
    pcp121_odBoxOk 17
      ⟨73, 74, 4, 30, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_2 :
    pcp121_odBoxOk 17
      ⟨74, 75, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_3 :
    pcp121_odBoxOk 17
      ⟨75, 76, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_4 :
    pcp121_odBoxOk 17
      ⟨76, 77, 4, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_5 :
    pcp121_odBoxOk 17
      ⟨77, 79, 4, 29, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_6 :
    pcp121_odBoxOk 17
      ⟨79, 81, 4, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_7 :
    pcp121_odBoxOk 17
      ⟨81, 83, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_8 :
    pcp121_odBoxOk 17
      ⟨83, 85, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_9 :
    pcp121_odBoxOk 17
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_10 :
    pcp121_odBoxOk 17
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_11 :
    pcp121_odBoxOk 17
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_12 :
    pcp121_odBoxOk 17
      ⟨91, 93, 4, 26, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_13 :
    pcp121_odBoxOk 17
      ⟨93, 95, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_14 :
    pcp121_odBoxOk 17
      ⟨95, 97, 4, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_15 :
    pcp121_odBoxOk 17
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_16 :
    pcp121_odBoxOk 17
      ⟨99, 103, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_17 :
    pcp121_odBoxOk 17
      ⟨103, 107, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_18 :
    pcp121_odBoxOk 17
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_19 :
    pcp121_odBoxOk 17
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_20 :
    pcp121_odBoxOk 17
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_21 :
    pcp121_odBoxOk 17
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_22 :
    pcp121_odBoxOk 17
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_23 :
    pcp121_odBoxOk 17
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_24 :
    pcp121_odBoxOk 17
      ⟨131, 135, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_25 :
    pcp121_odBoxOk 17
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_26 :
    pcp121_odBoxOk 17
      ⟨139, 147, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_27 :
    pcp121_odBoxOk 17
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_28 :
    pcp121_odBoxOk 17
      ⟨155, 163, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_29 :
    pcp121_odBoxOk 17
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_30 :
    pcp121_odBoxOk 17
      ⟨171, 179, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_31 :
    pcp121_odBoxOk 17
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od17_s0_32 :
    pcp121_odBoxOk 17
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp121_od17_s0_boxes : List OddFastBox :=
  [⟨72, 73, 4, 30, 6, 1, true⟩, ⟨73, 74, 4, 30, 6, 1, true⟩, ⟨74, 75, 4, 30, 6, 1, false⟩,
   ⟨75, 76, 4, 30, 6, 1, false⟩, ⟨76, 77, 4, 29, 6, 1, false⟩, ⟨77, 79, 4, 29, 10, 1, false⟩,
   ⟨79, 81, 4, 29, 8, 1, false⟩, ⟨81, 83, 4, 28, 7, 1, false⟩, ⟨83, 85, 4, 28, 7, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 93, 4, 26, 9, 0, false⟩, ⟨93, 95, 4, 25, 6, 0, false⟩, ⟨95, 97, 4, 25, 6, 0, false⟩,
   ⟨97, 99, 4, 24, 5, 0, false⟩, ⟨99, 103, 4, 24, 8, 1, false⟩, ⟨103, 107, 4, 23, 8, 0, false⟩,
   ⟨107, 111, 4, 22, 6, 0, false⟩, ⟨111, 115, 4, 21, 5, 0, false⟩, ⟨115, 119, 4, 20, 5, 0, false⟩,
   ⟨119, 123, 4, 19, 5, 0, false⟩, ⟨123, 127, 4, 18, 5, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 4, 0, false⟩, ⟨135, 139, 4, 15, 4, 0, false⟩, ⟨139, 147, 4, 14, 6, 0, false⟩,
   ⟨147, 155, 4, 12, 6, 0, false⟩, ⟨155, 163, 4, 10, 5, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩,
   ⟨171, 179, 4, 6, 4, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp121_od17_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 17 48 1 384 8 72 4 pcp121_od17_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od17_s0_32 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od17_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 17
        72 4 384 8) :=
  pcp121_oddSeg 17 72 4 (by decide) 384 8 (by decide)
    pcp121_od17_s0_boxes rfl pcp121_od17_s0_ok

theorem pcp121_od18_s0_0 :
    pcp121_odBoxOk 18
      ⟨76, 77, 4, 29, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_1 :
    pcp121_odBoxOk 18
      ⟨77, 79, 4, 29, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_2 :
    pcp121_odBoxOk 18
      ⟨79, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_3 :
    pcp121_odBoxOk 18
      ⟨81, 83, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_4 :
    pcp121_odBoxOk 18
      ⟨83, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_5 :
    pcp121_odBoxOk 18
      ⟨85, 87, 4, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_6 :
    pcp121_odBoxOk 18
      ⟨87, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_7 :
    pcp121_odBoxOk 18
      ⟨89, 93, 4, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_8 :
    pcp121_odBoxOk 18
      ⟨93, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_9 :
    pcp121_odBoxOk 18
      ⟨97, 101, 4, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_10 :
    pcp121_odBoxOk 18
      ⟨101, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_11 :
    pcp121_odBoxOk 18
      ⟨105, 109, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_12 :
    pcp121_odBoxOk 18
      ⟨109, 113, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_13 :
    pcp121_odBoxOk 18
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_14 :
    pcp121_odBoxOk 18
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_15 :
    pcp121_odBoxOk 18
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_16 :
    pcp121_odBoxOk 18
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_17 :
    pcp121_odBoxOk 18
      ⟨129, 133, 4, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_18 :
    pcp121_odBoxOk 18
      ⟨133, 141, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_19 :
    pcp121_odBoxOk 18
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_20 :
    pcp121_odBoxOk 18
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_21 :
    pcp121_odBoxOk 18
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_22 :
    pcp121_odBoxOk 18
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_23 :
    pcp121_odBoxOk 18
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp121_od18_s0_24 :
    pcp121_odBoxOk 18
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp121_od18_s0_boxes : List OddFastBox :=
  [⟨76, 77, 4, 29, 7, 1, true⟩, ⟨77, 79, 4, 29, 8, 4, true⟩, ⟨79, 81, 4, 29, 7, 1, false⟩,
   ⟨81, 83, 4, 28, 6, 1, false⟩, ⟨83, 85, 4, 28, 6, 1, false⟩, ⟨85, 87, 4, 27, 5, 1, false⟩,
   ⟨87, 89, 4, 27, 6, 0, false⟩, ⟨89, 93, 4, 26, 8, 1, false⟩, ⟨93, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 101, 4, 24, 7, 0, false⟩, ⟨101, 105, 4, 23, 6, 0, false⟩, ⟨105, 109, 4, 22, 5, 0, false⟩,
   ⟨109, 113, 4, 21, 5, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩, ⟨117, 121, 4, 19, 5, 0, false⟩,
   ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 4, 0, false⟩,
   ⟨133, 141, 4, 15, 7, 1, false⟩, ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 6, 0, false⟩,
   ⟨157, 165, 4, 9, 5, 0, false⟩, ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩,
   ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp121_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp121_pPos pcp121_pNeg pcp121_pPosCol pcp121_pNegCol
      2057 2060 5445 5460 4000 18 48 1 192 4 76 4 pcp121_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp121_od18_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp121_od18_s0 :
    OnRect 2057 2060 5445 5460 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp121_alpha 48 1 18
        76 4 192 4) :=
  pcp121_oddSeg 18 76 4 (by decide) 192 4 (by decide)
    pcp121_od18_s0_boxes rfl pcp121_od18_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
