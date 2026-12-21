/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP026Core

/-!
# Parent Odd Continuum Chunk 13 for `[1027/2000,103/200]x[51/40,257/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp026_od20_s0_0 :
    pcp026_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_1 :
    pcp026_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_2 :
    pcp026_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_3 :
    pcp026_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_4 :
    pcp026_odBoxOk 20
      ⟨23, 24, 1, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_5 :
    pcp026_odBoxOk 20
      ⟨24, 25, 1, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_6 :
    pcp026_odBoxOk 20
      ⟨25, 26, 1, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_7 :
    pcp026_odBoxOk 20
      ⟨26, 27, 1, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_8 :
    pcp026_odBoxOk 20
      ⟨27, 28, 1, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_9 :
    pcp026_odBoxOk 20
      ⟨28, 29, 1, 20, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_10 :
    pcp026_odBoxOk 20
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_11 :
    pcp026_odBoxOk 20
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_12 :
    pcp026_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_13 :
    pcp026_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_14 :
    pcp026_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_15 :
    pcp026_odBoxOk 20
      ⟨34, 36, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_16 :
    pcp026_odBoxOk 20
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_17 :
    pcp026_odBoxOk 20
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_18 :
    pcp026_odBoxOk 20
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_19 :
    pcp026_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_20 :
    pcp026_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od20_s0_21 :
    pcp026_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 1, true⟩, ⟨43, 44, 2, 27, 9, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨23, 24, 1, 25, 9, 1, false⟩, ⟨24, 25, 1, 24, 7, 1, false⟩,
   ⟨25, 26, 1, 23, 6, 1, false⟩, ⟨26, 27, 1, 22, 6, 1, false⟩, ⟨27, 28, 1, 21, 6, 1, false⟩,
   ⟨28, 29, 1, 20, 12, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 36, 1, 14, 7, 1, false⟩, ⟨36, 38, 1, 12, 7, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp026_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 20 48 1 48 1 42 2 pcp026_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od20_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od20_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 20
        42 2 48 1) :=
  pcp026_oddSeg 20 42 2 (by decide) 48 1 (by decide)
    pcp026_od20_s0_boxes rfl pcp026_od20_s0_ok

theorem pcp026_od21_s0_0 :
    pcp026_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_1 :
    pcp026_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_2 :
    pcp026_odBoxOk 21
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_3 :
    pcp026_odBoxOk 21
      ⟨47, 49, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_4 :
    pcp026_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_5 :
    pcp026_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_6 :
    pcp026_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_7 :
    pcp026_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_8 :
    pcp026_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_9 :
    pcp026_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_10 :
    pcp026_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_11 :
    pcp026_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_12 :
    pcp026_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_13 :
    pcp026_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_14 :
    pcp026_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_15 :
    pcp026_odBoxOk 21
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_16 :
    pcp026_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_17 :
    pcp026_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_18 :
    pcp026_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od21_s0_19 :
    pcp026_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp026_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 1, true⟩, ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 7, 0, false⟩,
   ⟨47, 49, 2, 25, 8, 1, false⟩, ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩,
   ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 71, 2, 15, 7, 1, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp026_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 21 48 1 96 2 44 2 pcp026_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od21_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od21_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 21
        44 2 96 2) :=
  pcp026_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp026_od21_s0_boxes rfl pcp026_od21_s0_ok

theorem pcp026_od22_s0_0 :
    pcp026_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_1 :
    pcp026_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_2 :
    pcp026_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_3 :
    pcp026_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_4 :
    pcp026_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_5 :
    pcp026_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_6 :
    pcp026_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_7 :
    pcp026_odBoxOk 22
      ⟨57, 59, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_8 :
    pcp026_odBoxOk 22
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_9 :
    pcp026_odBoxOk 22
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_10 :
    pcp026_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_11 :
    pcp026_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_12 :
    pcp026_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_13 :
    pcp026_odBoxOk 22
      ⟨69, 73, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_14 :
    pcp026_odBoxOk 22
      ⟨73, 77, 2, 12, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_15 :
    pcp026_odBoxOk 22
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_16 :
    pcp026_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_17 :
    pcp026_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_18 :
    pcp026_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od22_s0_19 :
    pcp026_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 1, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 5, 1, false⟩,
   ⟨49, 51, 2, 24, 8, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 6, 1, false⟩,
   ⟨55, 57, 2, 21, 6, 1, false⟩, ⟨57, 59, 2, 20, 7, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩,
   ⟨61, 63, 2, 18, 6, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 73, 2, 14, 8, 1, false⟩, ⟨73, 77, 2, 12, 11, 0, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp026_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 22 48 1 192 4 46 2 pcp026_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od22_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od22_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 22
        46 2 192 4) :=
  pcp026_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp026_od22_s0_boxes rfl pcp026_od22_s0_ok

theorem pcp026_od23_s0_0 :
    pcp026_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_1 :
    pcp026_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_2 :
    pcp026_odBoxOk 23
      ⟨25, 26, 1, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_3 :
    pcp026_odBoxOk 23
      ⟨26, 27, 1, 22, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_4 :
    pcp026_odBoxOk 23
      ⟨27, 28, 1, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_5 :
    pcp026_odBoxOk 23
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_6 :
    pcp026_odBoxOk 23
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_7 :
    pcp026_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_8 :
    pcp026_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_9 :
    pcp026_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_10 :
    pcp026_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_11 :
    pcp026_odBoxOk 23
      ⟨34, 36, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_12 :
    pcp026_odBoxOk 23
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_13 :
    pcp026_odBoxOk 23
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_14 :
    pcp026_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_15 :
    pcp026_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_16 :
    pcp026_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od23_s0_17 :
    pcp026_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨25, 26, 1, 23, 9, 1, false⟩,
   ⟨26, 27, 1, 22, 9, 0, false⟩, ⟨27, 28, 1, 21, 7, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩,
   ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 36, 1, 14, 7, 1, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp026_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 23 48 1 48 1 48 2 pcp026_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od23_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od23_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 23
        48 2 48 1) :=
  pcp026_oddSeg 23 48 2 (by decide) 48 1 (by decide)
    pcp026_od23_s0_boxes rfl pcp026_od23_s0_ok

theorem pcp026_od24_s0_0 :
    pcp026_odBoxOk 24
      ⟨50, 51, 2, 23, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_1 :
    pcp026_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_2 :
    pcp026_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_3 :
    pcp026_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_4 :
    pcp026_odBoxOk 24
      ⟨55, 57, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_5 :
    pcp026_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_6 :
    pcp026_odBoxOk 24
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_7 :
    pcp026_odBoxOk 24
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_8 :
    pcp026_odBoxOk 24
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_9 :
    pcp026_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_10 :
    pcp026_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_11 :
    pcp026_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_12 :
    pcp026_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_13 :
    pcp026_odBoxOk 24
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_14 :
    pcp026_odBoxOk 24
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_15 :
    pcp026_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_16 :
    pcp026_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od24_s0_17 :
    pcp026_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp026_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 6, 1, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 5, 1, false⟩,
   ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 6, 1, false⟩, ⟨57, 59, 2, 20, 6, 1, false⟩,
   ⟨59, 61, 2, 19, 7, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 7, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp026_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 24 48 1 96 2 50 2 pcp026_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od24_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 24
        50 2 96 2) :=
  pcp026_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp026_od24_s0_boxes rfl pcp026_od24_s0_ok

theorem pcp026_od25_s0_0 :
    pcp026_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_1 :
    pcp026_odBoxOk 25
      ⟨53, 54, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_2 :
    pcp026_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_3 :
    pcp026_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_4 :
    pcp026_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_5 :
    pcp026_odBoxOk 25
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_6 :
    pcp026_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_7 :
    pcp026_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_8 :
    pcp026_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_9 :
    pcp026_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_10 :
    pcp026_odBoxOk 25
      ⟨35, 37, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_11 :
    pcp026_odBoxOk 25
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_12 :
    pcp026_odBoxOk 25
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_13 :
    pcp026_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_14 :
    pcp026_odBoxOk 25
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od25_s0_15 :
    pcp026_odBoxOk 25
      ⟨45, 48, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
def pcp026_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 8, 3, true⟩, ⟨53, 54, 2, 22, 6, 1, false⟩, ⟨27, 28, 1, 21, 7, 1, false⟩,
   ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 7, 1, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 1, false⟩]
theorem pcp026_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 25 48 1 48 1 52 2 pcp026_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od25_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od25_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 25
        52 2 48 1) :=
  pcp026_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp026_od25_s0_boxes rfl pcp026_od25_s0_ok

theorem pcp026_od26_s0_0 :
    pcp026_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_1 :
    pcp026_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_2 :
    pcp026_odBoxOk 26
      ⟨56, 57, 2, 20, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_3 :
    pcp026_odBoxOk 26
      ⟨57, 59, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_4 :
    pcp026_odBoxOk 26
      ⟨59, 61, 2, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_5 :
    pcp026_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_6 :
    pcp026_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_7 :
    pcp026_odBoxOk 26
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_8 :
    pcp026_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_9 :
    pcp026_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_10 :
    pcp026_odBoxOk 26
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_11 :
    pcp026_odBoxOk 26
      ⟨75, 79, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_12 :
    pcp026_odBoxOk 26
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_13 :
    pcp026_odBoxOk 26
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_14 :
    pcp026_odBoxOk 26
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od26_s0_15 :
    pcp026_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp026_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 8, 0, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 10, 0, false⟩,
   ⟨57, 59, 2, 20, 6, 1, false⟩, ⟨59, 61, 2, 19, 9, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 6, 1, false⟩,
   ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp026_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 26 48 1 96 2 54 2 pcp026_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od26_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 26
        54 2 96 2) :=
  pcp026_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp026_od26_s0_boxes rfl pcp026_od26_s0_ok

theorem pcp026_od27_s0_0 :
    pcp026_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_1 :
    pcp026_odBoxOk 27
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_2 :
    pcp026_odBoxOk 27
      ⟨29, 30, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_3 :
    pcp026_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_4 :
    pcp026_odBoxOk 27
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_5 :
    pcp026_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_6 :
    pcp026_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_7 :
    pcp026_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_8 :
    pcp026_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_9 :
    pcp026_odBoxOk 27
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_10 :
    pcp026_odBoxOk 27
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_11 :
    pcp026_odBoxOk 27
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_12 :
    pcp026_odBoxOk 27
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_13 :
    pcp026_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od27_s0_14 :
    pcp026_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 3, true⟩, ⟨57, 58, 2, 20, 7, 0, false⟩, ⟨29, 30, 1, 19, 8, 0, false⟩,
   ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 7, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp026_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 27 48 1 48 1 56 2 pcp026_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od27_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od27_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 27
        56 2 48 1) :=
  pcp026_oddSeg 27 56 2 (by decide) 48 1 (by decide)
    pcp026_od27_s0_boxes rfl pcp026_od27_s0_ok

theorem pcp026_od28_s0_0 :
    pcp026_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_1 :
    pcp026_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_2 :
    pcp026_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_3 :
    pcp026_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_4 :
    pcp026_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_5 :
    pcp026_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_6 :
    pcp026_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_7 :
    pcp026_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_8 :
    pcp026_odBoxOk 28
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_9 :
    pcp026_odBoxOk 28
      ⟨38, 40, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_10 :
    pcp026_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_11 :
    pcp026_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_12 :
    pcp026_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od28_s0_13 :
    pcp026_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 0, true⟩, ⟨59, 60, 2, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 8, 1, false⟩,
   ⟨31, 32, 1, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 7, 1, false⟩,
   ⟨38, 40, 1, 10, 9, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp026_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 28 48 1 48 1 58 2 pcp026_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od28_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 28
        58 2 48 1) :=
  pcp026_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp026_od28_s0_boxes rfl pcp026_od28_s0_ok

theorem pcp026_od29_s0_0 :
    pcp026_odBoxOk 29
      ⟨60, 61, 2, 18, 10, 0, true⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_1 :
    pcp026_odBoxOk 29
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_2 :
    pcp026_odBoxOk 29
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_3 :
    pcp026_odBoxOk 29
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_4 :
    pcp026_odBoxOk 29
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_5 :
    pcp026_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_6 :
    pcp026_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_7 :
    pcp026_odBoxOk 29
      ⟨36, 38, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_8 :
    pcp026_odBoxOk 29
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_9 :
    pcp026_odBoxOk 29
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_10 :
    pcp026_odBoxOk 29
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_11 :
    pcp026_odBoxOk 29
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp026_od29_s0_12 :
    pcp026_odBoxOk 29
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp026_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 10, 0, true⟩, ⟨61, 62, 2, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 7, 0, false⟩,
   ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 8, 1, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp026_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp026_pPos pcp026_pNeg pcp026_pPosCol pcp026_pNegCol
      1027 1030 2550 2570 2000 29 48 1 48 1 60 2 pcp026_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp026_od29_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp026_od29_s0 :
    OnRect 1027 1030 2550 2570 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp026_alpha 48 1 29
        60 2 48 1) :=
  pcp026_oddSeg 29 60 2 (by decide) 48 1 (by decide)
    pcp026_od29_s0_boxes rfl pcp026_od29_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
