/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP052Core

/-!
# Parent Odd Continuum Chunk 13 for `[1027/2000,103/200]x[257/200,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp052_od21_s0_0 :
    pcp052_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_1 :
    pcp052_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_2 :
    pcp052_odBoxOk 21
      ⟨46, 47, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_3 :
    pcp052_odBoxOk 21
      ⟨47, 49, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_4 :
    pcp052_odBoxOk 21
      ⟨49, 51, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_5 :
    pcp052_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_6 :
    pcp052_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_7 :
    pcp052_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_8 :
    pcp052_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_9 :
    pcp052_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_10 :
    pcp052_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_11 :
    pcp052_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_12 :
    pcp052_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_13 :
    pcp052_odBoxOk 21
      ⟨67, 71, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_14 :
    pcp052_odBoxOk 21
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_15 :
    pcp052_odBoxOk 21
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_16 :
    pcp052_odBoxOk 21
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_17 :
    pcp052_odBoxOk 21
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_18 :
    pcp052_odBoxOk 21
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od21_s0_19 :
    pcp052_odBoxOk 21
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp052_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 3, true⟩, ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 5, 0, false⟩,
   ⟨47, 49, 2, 25, 8, 1, false⟩, ⟨49, 51, 2, 24, 8, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 71, 2, 15, 7, 1, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp052_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 21 48 1 96 2 44 2 pcp052_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od21_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od21_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 21
        44 2 96 2) :=
  pcp052_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp052_od21_s0_boxes rfl pcp052_od21_s0_ok

theorem pcp052_od22_s0_0 :
    pcp052_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_1 :
    pcp052_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_2 :
    pcp052_odBoxOk 22
      ⟨48, 49, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_3 :
    pcp052_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_4 :
    pcp052_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_5 :
    pcp052_odBoxOk 22
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_6 :
    pcp052_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_7 :
    pcp052_odBoxOk 22
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_8 :
    pcp052_odBoxOk 22
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_9 :
    pcp052_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_10 :
    pcp052_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_11 :
    pcp052_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_12 :
    pcp052_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_13 :
    pcp052_odBoxOk 22
      ⟨69, 73, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_14 :
    pcp052_odBoxOk 22
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_15 :
    pcp052_odBoxOk 22
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_16 :
    pcp052_odBoxOk 22
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_17 :
    pcp052_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_18 :
    pcp052_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od22_s0_19 :
    pcp052_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 0, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 7, 0, false⟩,
   ⟨49, 51, 2, 24, 8, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 73, 2, 14, 8, 1, false⟩, ⟨73, 77, 2, 12, 7, 0, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp052_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 22 48 1 192 4 46 2 pcp052_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od22_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od22_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 22
        46 2 192 4) :=
  pcp052_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp052_od22_s0_boxes rfl pcp052_od22_s0_ok

theorem pcp052_od23_s0_0 :
    pcp052_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_1 :
    pcp052_odBoxOk 23
      ⟨49, 50, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_2 :
    pcp052_odBoxOk 23
      ⟨25, 26, 1, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_3 :
    pcp052_odBoxOk 23
      ⟨26, 27, 1, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_4 :
    pcp052_odBoxOk 23
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_5 :
    pcp052_odBoxOk 23
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_6 :
    pcp052_odBoxOk 23
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_7 :
    pcp052_odBoxOk 23
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_8 :
    pcp052_odBoxOk 23
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_9 :
    pcp052_odBoxOk 23
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_10 :
    pcp052_odBoxOk 23
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_11 :
    pcp052_odBoxOk 23
      ⟨34, 36, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_12 :
    pcp052_odBoxOk 23
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_13 :
    pcp052_odBoxOk 23
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_14 :
    pcp052_odBoxOk 23
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_15 :
    pcp052_odBoxOk 23
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_16 :
    pcp052_odBoxOk 23
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od23_s0_17 :
    pcp052_odBoxOk 23
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 3, true⟩, ⟨49, 50, 2, 24, 8, 0, false⟩, ⟨25, 26, 1, 23, 9, 1, false⟩,
   ⟨26, 27, 1, 22, 7, 0, false⟩, ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩,
   ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 36, 1, 14, 7, 1, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 23 48 1 48 1 48 2 pcp052_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od23_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od23_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 23
        48 2 48 1) :=
  pcp052_oddSeg 23 48 2 (by decide) 48 1 (by decide)
    pcp052_od23_s0_boxes rfl pcp052_od23_s0_ok

theorem pcp052_od24_s0_0 :
    pcp052_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_1 :
    pcp052_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_2 :
    pcp052_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_3 :
    pcp052_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_4 :
    pcp052_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_5 :
    pcp052_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_6 :
    pcp052_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_7 :
    pcp052_odBoxOk 24
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_8 :
    pcp052_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_9 :
    pcp052_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_10 :
    pcp052_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_11 :
    pcp052_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_12 :
    pcp052_odBoxOk 24
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_13 :
    pcp052_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_14 :
    pcp052_odBoxOk 24
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_15 :
    pcp052_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_16 :
    pcp052_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od24_s0_17 :
    pcp052_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp052_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 0, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 7, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp052_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 24 48 1 96 2 50 2 pcp052_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od24_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 24
        50 2 96 2) :=
  pcp052_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp052_od24_s0_boxes rfl pcp052_od24_s0_ok

theorem pcp052_od25_s0_0 :
    pcp052_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_1 :
    pcp052_odBoxOk 25
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_2 :
    pcp052_odBoxOk 25
      ⟨27, 28, 1, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_3 :
    pcp052_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_4 :
    pcp052_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_5 :
    pcp052_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_6 :
    pcp052_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_7 :
    pcp052_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_8 :
    pcp052_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_9 :
    pcp052_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_10 :
    pcp052_odBoxOk 25
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_11 :
    pcp052_odBoxOk 25
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_12 :
    pcp052_odBoxOk 25
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_13 :
    pcp052_odBoxOk 25
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_14 :
    pcp052_odBoxOk 25
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od25_s0_15 :
    pcp052_odBoxOk 25
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp052_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 8, 0, true⟩, ⟨53, 54, 2, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 8, 0, false⟩,
   ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 8, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp052_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 25 48 1 48 1 52 2 pcp052_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od25_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od25_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 25
        52 2 48 1) :=
  pcp052_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp052_od25_s0_boxes rfl pcp052_od25_s0_ok

theorem pcp052_od26_s0_0 :
    pcp052_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_1 :
    pcp052_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_2 :
    pcp052_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_3 :
    pcp052_odBoxOk 26
      ⟨57, 59, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_4 :
    pcp052_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_5 :
    pcp052_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_6 :
    pcp052_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_7 :
    pcp052_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_8 :
    pcp052_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_9 :
    pcp052_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_10 :
    pcp052_odBoxOk 26
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_11 :
    pcp052_odBoxOk 26
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_12 :
    pcp052_odBoxOk 26
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_13 :
    pcp052_odBoxOk 26
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_14 :
    pcp052_odBoxOk 26
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od26_s0_15 :
    pcp052_odBoxOk 26
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp052_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 6, 0, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 8, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 7, 0, false⟩,
   ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp052_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 26 48 1 96 2 54 2 pcp052_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od26_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 26
        54 2 96 2) :=
  pcp052_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp052_od26_s0_boxes rfl pcp052_od26_s0_ok

theorem pcp052_od27_s0_0 :
    pcp052_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_1 :
    pcp052_odBoxOk 27
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_2 :
    pcp052_odBoxOk 27
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_3 :
    pcp052_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_4 :
    pcp052_odBoxOk 27
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_5 :
    pcp052_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_6 :
    pcp052_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_7 :
    pcp052_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_8 :
    pcp052_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_9 :
    pcp052_odBoxOk 27
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_10 :
    pcp052_odBoxOk 27
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_11 :
    pcp052_odBoxOk 27
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_12 :
    pcp052_odBoxOk 27
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_13 :
    pcp052_odBoxOk 27
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od27_s0_14 :
    pcp052_odBoxOk 27
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 7, 0, false⟩,
   ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 7, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 27 48 1 48 1 56 2 pcp052_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od27_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od27_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 27
        56 2 48 1) :=
  pcp052_oddSeg 27 56 2 (by decide) 48 1 (by decide)
    pcp052_od27_s0_boxes rfl pcp052_od27_s0_ok

theorem pcp052_od28_s0_0 :
    pcp052_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_1 :
    pcp052_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_2 :
    pcp052_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_3 :
    pcp052_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_4 :
    pcp052_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_5 :
    pcp052_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_6 :
    pcp052_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_7 :
    pcp052_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_8 :
    pcp052_odBoxOk 28
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_9 :
    pcp052_odBoxOk 28
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_10 :
    pcp052_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_11 :
    pcp052_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_12 :
    pcp052_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od28_s0_13 :
    pcp052_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 6, 0, true⟩, ⟨59, 60, 2, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 8, 1, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 7, 1, false⟩,
   ⟨38, 40, 1, 10, 7, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 28 48 1 48 1 58 2 pcp052_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od28_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 28
        58 2 48 1) :=
  pcp052_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp052_od28_s0_boxes rfl pcp052_od28_s0_ok

theorem pcp052_od29_s0_0 :
    pcp052_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_1 :
    pcp052_odBoxOk 29
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_2 :
    pcp052_odBoxOk 29
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_3 :
    pcp052_odBoxOk 29
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_4 :
    pcp052_odBoxOk 29
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_5 :
    pcp052_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_6 :
    pcp052_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_7 :
    pcp052_odBoxOk 29
      ⟨36, 38, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_8 :
    pcp052_odBoxOk 29
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_9 :
    pcp052_odBoxOk 29
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_10 :
    pcp052_odBoxOk 29
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_11 :
    pcp052_odBoxOk 29
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od29_s0_12 :
    pcp052_odBoxOk 29
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨61, 62, 2, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 7, 0, false⟩,
   ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 8, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 29 48 1 48 1 60 2 pcp052_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od29_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od29_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 29
        60 2 48 1) :=
  pcp052_oddSeg 29 60 2 (by decide) 48 1 (by decide)
    pcp052_od29_s0_boxes rfl pcp052_od29_s0_ok

theorem pcp052_od30_s0_0 :
    pcp052_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_1 :
    pcp052_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_2 :
    pcp052_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_3 :
    pcp052_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_4 :
    pcp052_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_5 :
    pcp052_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_6 :
    pcp052_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_7 :
    pcp052_odBoxOk 30
      ⟨37, 39, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_8 :
    pcp052_odBoxOk 30
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_9 :
    pcp052_odBoxOk 30
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_10 :
    pcp052_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_11 :
    pcp052_odBoxOk 30
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od30_s0_12 :
    pcp052_odBoxOk 30
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 6, 0, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 8, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 7, 1, false⟩, ⟨39, 41, 1, 9, 7, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp052_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 30 48 1 96 2 62 2 pcp052_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od30_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od30_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 30
        62 2 96 2) :=
  pcp052_oddSeg 30 62 2 (by decide) 96 2 (by decide)
    pcp052_od30_s0_boxes rfl pcp052_od30_s0_ok

theorem pcp052_od31_s0_0 :
    pcp052_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_1 :
    pcp052_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_2 :
    pcp052_odBoxOk 31
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_3 :
    pcp052_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_4 :
    pcp052_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_5 :
    pcp052_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_6 :
    pcp052_odBoxOk 31
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_7 :
    pcp052_odBoxOk 31
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_8 :
    pcp052_odBoxOk 31
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_9 :
    pcp052_odBoxOk 31
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_10 :
    pcp052_odBoxOk 31
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od31_s0_11 :
    pcp052_odBoxOk 31
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨65, 66, 2, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 8, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp052_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 31 48 1 96 2 64 2 pcp052_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od31_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od31_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 31
        64 2 96 2) :=
  pcp052_oddSeg 31 64 2 (by decide) 96 2 (by decide)
    pcp052_od31_s0_boxes rfl pcp052_od31_s0_ok

theorem pcp052_od32_s0_0 :
    pcp052_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_1 :
    pcp052_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_2 :
    pcp052_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_3 :
    pcp052_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_4 :
    pcp052_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_5 :
    pcp052_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_6 :
    pcp052_odBoxOk 32
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_7 :
    pcp052_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_8 :
    pcp052_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_9 :
    pcp052_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od32_s0_10 :
    pcp052_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 6, 0, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 9, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 39, 1, 11, 8, 1, false⟩,
   ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp052_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 32 48 1 96 2 66 2 pcp052_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od32_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od32_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 32
        66 2 96 2) :=
  pcp052_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp052_od32_s0_boxes rfl pcp052_od32_s0_ok

theorem pcp052_od33_s0_0 :
    pcp052_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_1 :
    pcp052_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_2 :
    pcp052_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_3 :
    pcp052_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_4 :
    pcp052_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_5 :
    pcp052_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_6 :
    pcp052_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_7 :
    pcp052_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_8 :
    pcp052_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od33_s0_9 :
    pcp052_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨69, 70, 2, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 33 48 1 48 1 68 2 pcp052_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od33_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od33_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 33
        68 2 48 1) :=
  pcp052_oddSeg 33 68 2 (by decide) 48 1 (by decide)
    pcp052_od33_s0_boxes rfl pcp052_od33_s0_ok

theorem pcp052_od34_s0_0 :
    pcp052_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_1 :
    pcp052_odBoxOk 34
      ⟨71, 72, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_2 :
    pcp052_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_3 :
    pcp052_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_4 :
    pcp052_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_5 :
    pcp052_odBoxOk 34
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_6 :
    pcp052_odBoxOk 34
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_7 :
    pcp052_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_8 :
    pcp052_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od34_s0_9 :
    pcp052_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 6, 0, true⟩, ⟨71, 72, 2, 13, 8, 0, false⟩, ⟨36, 37, 1, 12, 8, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 7, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp052_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 34 48 1 96 2 70 2 pcp052_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od34_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od34_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 34
        70 2 96 2) :=
  pcp052_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp052_od34_s0_boxes rfl pcp052_od34_s0_ok

theorem pcp052_od35_s0_0 :
    pcp052_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_1 :
    pcp052_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_2 :
    pcp052_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_3 :
    pcp052_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_4 :
    pcp052_odBoxOk 35
      ⟨39, 41, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_5 :
    pcp052_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_6 :
    pcp052_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_7 :
    pcp052_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od35_s0_8 :
    pcp052_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 7, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp052_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 35 48 1 96 2 72 2 pcp052_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od35_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od35_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 35
        72 2 96 2) :=
  pcp052_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp052_od35_s0_boxes rfl pcp052_od35_s0_ok

theorem pcp052_od36_s0_0 :
    pcp052_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_1 :
    pcp052_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_2 :
    pcp052_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_3 :
    pcp052_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_4 :
    pcp052_odBoxOk 36
      ⟨40, 42, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_5 :
    pcp052_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_6 :
    pcp052_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od36_s0_7 :
    pcp052_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 6, 0, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 42, 1, 8, 8, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 36 48 1 48 1 74 2 pcp052_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od36_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 36
        74 2 48 1) :=
  pcp052_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp052_od36_s0_boxes rfl pcp052_od36_s0_ok

theorem pcp052_od37_s0_0 :
    pcp052_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_1 :
    pcp052_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_2 :
    pcp052_odBoxOk 37
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_3 :
    pcp052_odBoxOk 37
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_4 :
    pcp052_odBoxOk 37
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_5 :
    pcp052_odBoxOk 37
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_6 :
    pcp052_odBoxOk 37
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od37_s0_7 :
    pcp052_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp052_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 37 48 1 96 2 76 2 pcp052_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od37_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od37_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 37
        76 2 96 2) :=
  pcp052_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp052_od37_s0_boxes rfl pcp052_od37_s0_ok

theorem pcp052_od38_s0_0 :
    pcp052_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od38_s0_1 :
    pcp052_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od38_s0_2 :
    pcp052_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od38_s0_3 :
    pcp052_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od38_s0_4 :
    pcp052_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od38_s0_5 :
    pcp052_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od38_s0_6 :
    pcp052_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 6, 0, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 38 48 1 48 1 78 2 pcp052_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od38_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 38
        78 2 48 1) :=
  pcp052_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp052_od38_s0_boxes rfl pcp052_od38_s0_ok

theorem pcp052_od39_s0_0 :
    pcp052_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od39_s0_1 :
    pcp052_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od39_s0_2 :
    pcp052_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od39_s0_3 :
    pcp052_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od39_s0_4 :
    pcp052_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od39_s0_5 :
    pcp052_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 39 48 1 48 1 80 2 pcp052_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od39_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od39_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 39
        80 2 48 1) :=
  pcp052_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp052_od39_s0_boxes rfl pcp052_od39_s0_ok

theorem pcp052_od40_s0_0 :
    pcp052_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od40_s0_1 :
    pcp052_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od40_s0_2 :
    pcp052_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od40_s0_3 :
    pcp052_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od40_s0_4 :
    pcp052_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od40_s0_5 :
    pcp052_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 5, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 40 48 1 48 1 82 2 pcp052_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od40_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 40
        82 2 48 1) :=
  pcp052_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp052_od40_s0_boxes rfl pcp052_od40_s0_ok

theorem pcp052_od41_s0_0 :
    pcp052_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od41_s0_1 :
    pcp052_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od41_s0_2 :
    pcp052_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od41_s0_3 :
    pcp052_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od41_s0_4 :
    pcp052_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 41 48 1 48 1 84 2 pcp052_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od41_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od41_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 41
        84 2 48 1) :=
  pcp052_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp052_od41_s0_boxes rfl pcp052_od41_s0_ok

theorem pcp052_od42_s0_0 :
    pcp052_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od42_s0_1 :
    pcp052_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od42_s0_2 :
    pcp052_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od42_s0_3 :
    pcp052_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od42_s0_4 :
    pcp052_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp052_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp052_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 42 48 1 48 1 86 2 pcp052_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od42_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 42
        86 2 48 1) :=
  pcp052_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp052_od42_s0_boxes rfl pcp052_od42_s0_ok

theorem pcp052_od43_s0_0 :
    pcp052_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od43_s0_1 :
    pcp052_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od43_s0_2 :
    pcp052_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od43_s0_3 :
    pcp052_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp052_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp052_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 43 48 1 48 1 88 2 pcp052_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od43_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od43_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 43
        88 2 48 1) :=
  pcp052_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp052_od43_s0_boxes rfl pcp052_od43_s0_ok

theorem pcp052_od44_s0_0 :
    pcp052_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od44_s0_1 :
    pcp052_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od44_s0_2 :
    pcp052_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od44_s0_3 :
    pcp052_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp052_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp052_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 44 48 1 48 1 90 2 pcp052_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od44_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 44
        90 2 48 1) :=
  pcp052_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp052_od44_s0_boxes rfl pcp052_od44_s0_ok

theorem pcp052_od45_s0_0 :
    pcp052_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od45_s0_1 :
    pcp052_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od45_s0_2 :
    pcp052_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp052_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp052_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 45 48 1 48 1 92 2 pcp052_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od45_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 45
        92 2 48 1) :=
  pcp052_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp052_od45_s0_boxes rfl pcp052_od45_s0_ok

theorem pcp052_od46_s0_0 :
    pcp052_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp052_od46_s0_1 :
    pcp052_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp052_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp052_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 46 48 1 96 2 94 2 pcp052_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od46_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 46
        94 2 96 2) :=
  pcp052_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp052_od46_s0_boxes rfl pcp052_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
