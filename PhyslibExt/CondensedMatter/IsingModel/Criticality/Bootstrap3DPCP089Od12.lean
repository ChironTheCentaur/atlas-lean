/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP089Core

/-!
# Parent Odd Continuum Chunk 12 for `[129/250,517/1000]x[5/4,63/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp089_od20_s0_0 :
    pcp089_odBoxOk 20
      ⟨42, 43, 2, 27, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_1 :
    pcp089_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_2 :
    pcp089_odBoxOk 20
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_3 :
    pcp089_odBoxOk 20
      ⟨45, 47, 2, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_4 :
    pcp089_odBoxOk 20
      ⟨47, 49, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_5 :
    pcp089_odBoxOk 20
      ⟨49, 51, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_6 :
    pcp089_odBoxOk 20
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_7 :
    pcp089_odBoxOk 20
      ⟨53, 57, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_8 :
    pcp089_odBoxOk 20
      ⟨57, 61, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_9 :
    pcp089_odBoxOk 20
      ⟨61, 65, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_10 :
    pcp089_odBoxOk 20
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_11 :
    pcp089_odBoxOk 20
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_12 :
    pcp089_odBoxOk 20
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_13 :
    pcp089_odBoxOk 20
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_14 :
    pcp089_odBoxOk 20
      ⟨81, 89, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od20_s0_15 :
    pcp089_odBoxOk 20
      ⟨89, 96, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp089_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 6, 1, true⟩, ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 5, 1, false⟩,
   ⟨45, 47, 2, 26, 7, 1, false⟩, ⟨47, 49, 2, 25, 6, 1, false⟩, ⟨49, 51, 2, 24, 6, 0, false⟩,
   ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 57, 2, 22, 7, 1, false⟩, ⟨57, 61, 2, 20, 7, 0, false⟩,
   ⟨61, 65, 2, 18, 6, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩, ⟨69, 73, 2, 14, 6, 0, false⟩,
   ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 89, 2, 8, 6, 0, false⟩,
   ⟨89, 96, 2, 4, 4, 0, false⟩]
theorem pcp089_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 20 48 1 96 2 42 2 pcp089_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od20_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od20_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 20
        42 2 96 2) :=
  pcp089_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp089_od20_s0_boxes rfl pcp089_od20_s0_ok

theorem pcp089_od21_s0_0 :
    pcp089_odBoxOk 21
      ⟨44, 45, 2, 26, 9, 3, true⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_1 :
    pcp089_odBoxOk 21
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_2 :
    pcp089_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_3 :
    pcp089_odBoxOk 21
      ⟨47, 49, 2, 25, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_4 :
    pcp089_odBoxOk 21
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_5 :
    pcp089_odBoxOk 21
      ⟨51, 53, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_6 :
    pcp089_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_7 :
    pcp089_odBoxOk 21
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_8 :
    pcp089_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_9 :
    pcp089_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_10 :
    pcp089_odBoxOk 21
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_11 :
    pcp089_odBoxOk 21
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_12 :
    pcp089_odBoxOk 21
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_13 :
    pcp089_odBoxOk 21
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_14 :
    pcp089_odBoxOk 21
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_15 :
    pcp089_odBoxOk 21
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_16 :
    pcp089_odBoxOk 21
      ⟨73, 77, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_17 :
    pcp089_odBoxOk 21
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_18 :
    pcp089_odBoxOk 21
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_19 :
    pcp089_odBoxOk 21
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_20 :
    pcp089_odBoxOk 21
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od21_s0_21 :
    pcp089_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 9, 3, true⟩, ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 49, 2, 25, 9, 1, false⟩, ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 8, 0, false⟩,
   ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 5, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 4, 0, false⟩,
   ⟨71, 73, 2, 13, 4, 0, false⟩, ⟨73, 77, 2, 12, 6, 1, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩,
   ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp089_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 21 48 1 192 4 44 2 pcp089_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od21_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od21_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 21
        44 2 192 4) :=
  pcp089_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp089_od21_s0_boxes rfl pcp089_od21_s0_ok

theorem pcp089_od22_s0_0 :
    pcp089_odBoxOk 22
      ⟨46, 47, 2, 25, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_1 :
    pcp089_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_2 :
    pcp089_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_3 :
    pcp089_odBoxOk 22
      ⟨49, 51, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_4 :
    pcp089_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_5 :
    pcp089_odBoxOk 22
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_6 :
    pcp089_odBoxOk 22
      ⟨55, 59, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_7 :
    pcp089_odBoxOk 22
      ⟨59, 63, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_8 :
    pcp089_odBoxOk 22
      ⟨63, 67, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_9 :
    pcp089_odBoxOk 22
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_10 :
    pcp089_odBoxOk 22
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_11 :
    pcp089_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_12 :
    pcp089_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_13 :
    pcp089_odBoxOk 22
      ⟨83, 91, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od22_s0_14 :
    pcp089_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp089_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 6, 1, true⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 5, 1, false⟩,
   ⟨49, 51, 2, 24, 6, 1, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩,
   ⟨55, 59, 2, 21, 8, 1, false⟩, ⟨59, 63, 2, 19, 7, 0, false⟩, ⟨63, 67, 2, 17, 6, 0, false⟩,
   ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 91, 2, 7, 6, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp089_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 22 48 1 96 2 46 2 pcp089_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od22_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od22_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 22
        46 2 96 2) :=
  pcp089_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp089_od22_s0_boxes rfl pcp089_od22_s0_ok

theorem pcp089_od23_s0_0 :
    pcp089_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_1 :
    pcp089_odBoxOk 23
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_2 :
    pcp089_odBoxOk 23
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_3 :
    pcp089_odBoxOk 23
      ⟨51, 53, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_4 :
    pcp089_odBoxOk 23
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_5 :
    pcp089_odBoxOk 23
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_6 :
    pcp089_odBoxOk 23
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_7 :
    pcp089_odBoxOk 23
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_8 :
    pcp089_odBoxOk 23
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_9 :
    pcp089_odBoxOk 23
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_10 :
    pcp089_odBoxOk 23
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_11 :
    pcp089_odBoxOk 23
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_12 :
    pcp089_odBoxOk 23
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_13 :
    pcp089_odBoxOk 23
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_14 :
    pcp089_odBoxOk 23
      ⟨73, 77, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_15 :
    pcp089_odBoxOk 23
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_16 :
    pcp089_odBoxOk 23
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_17 :
    pcp089_odBoxOk 23
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_18 :
    pcp089_odBoxOk 23
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od23_s0_19 :
    pcp089_odBoxOk 23
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 3, true⟩, ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 5, 0, false⟩,
   ⟨51, 53, 2, 23, 7, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 4, 0, false⟩, ⟨73, 77, 2, 12, 7, 1, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp089_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 23 48 1 192 4 48 2 pcp089_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od23_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od23_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 23
        48 2 192 4) :=
  pcp089_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp089_od23_s0_boxes rfl pcp089_od23_s0_ok

theorem pcp089_od24_s0_0 :
    pcp089_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_1 :
    pcp089_odBoxOk 24
      ⟨51, 52, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_2 :
    pcp089_odBoxOk 24
      ⟨26, 27, 1, 22, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_3 :
    pcp089_odBoxOk 24
      ⟨27, 28, 1, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_4 :
    pcp089_odBoxOk 24
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_5 :
    pcp089_odBoxOk 24
      ⟨29, 31, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_6 :
    pcp089_odBoxOk 24
      ⟨31, 33, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_7 :
    pcp089_odBoxOk 24
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_8 :
    pcp089_odBoxOk 24
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_9 :
    pcp089_odBoxOk 24
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_10 :
    pcp089_odBoxOk 24
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_11 :
    pcp089_odBoxOk 24
      ⟨41, 45, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od24_s0_12 :
    pcp089_odBoxOk 24
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp089_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 0, true⟩, ⟨51, 52, 2, 23, 6, 1, false⟩, ⟨26, 27, 1, 22, 9, 1, false⟩,
   ⟨27, 28, 1, 21, 6, 0, false⟩, ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 31, 1, 19, 8, 0, false⟩,
   ⟨31, 33, 1, 17, 7, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩,
   ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 45, 1, 7, 6, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp089_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 24 48 1 48 1 50 2 pcp089_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od24_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od24_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 24
        50 2 48 1) :=
  pcp089_oddSeg 24 50 2 (by decide) 48 1 (by decide)
    pcp089_od24_s0_boxes rfl pcp089_od24_s0_ok

theorem pcp089_od25_s0_0 :
    pcp089_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 3, true⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_1 :
    pcp089_odBoxOk 25
      ⟨53, 54, 2, 22, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_2 :
    pcp089_odBoxOk 25
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_3 :
    pcp089_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_4 :
    pcp089_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_5 :
    pcp089_odBoxOk 25
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_6 :
    pcp089_odBoxOk 25
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_7 :
    pcp089_odBoxOk 25
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_8 :
    pcp089_odBoxOk 25
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_9 :
    pcp089_odBoxOk 25
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_10 :
    pcp089_odBoxOk 25
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_11 :
    pcp089_odBoxOk 25
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_12 :
    pcp089_odBoxOk 25
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_13 :
    pcp089_odBoxOk 25
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_14 :
    pcp089_odBoxOk 25
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_15 :
    pcp089_odBoxOk 25
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od25_s0_16 :
    pcp089_odBoxOk 25
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 6, 3, true⟩, ⟨53, 54, 2, 22, 9, 0, false⟩, ⟨27, 28, 1, 21, 7, 1, false⟩,
   ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 7, 1, false⟩,
   ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 25 48 1 48 1 52 2 pcp089_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od25_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od25_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 25
        52 2 48 1) :=
  pcp089_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp089_od25_s0_boxes rfl pcp089_od25_s0_ok

theorem pcp089_od26_s0_0 :
    pcp089_odBoxOk 26
      ⟨54, 55, 2, 21, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_1 :
    pcp089_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_2 :
    pcp089_odBoxOk 26
      ⟨28, 29, 1, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_3 :
    pcp089_odBoxOk 26
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_4 :
    pcp089_odBoxOk 26
      ⟨30, 32, 1, 18, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_5 :
    pcp089_odBoxOk 26
      ⟨32, 34, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_6 :
    pcp089_odBoxOk 26
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_7 :
    pcp089_odBoxOk 26
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_8 :
    pcp089_odBoxOk 26
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_9 :
    pcp089_odBoxOk 26
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_10 :
    pcp089_odBoxOk 26
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od26_s0_11 :
    pcp089_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 6, 0, true⟩, ⟨55, 56, 2, 21, 6, 1, false⟩, ⟨28, 29, 1, 20, 8, 1, false⟩,
   ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 32, 1, 18, 10, 0, false⟩, ⟨32, 34, 1, 16, 7, 0, false⟩,
   ⟨34, 36, 1, 14, 6, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 46, 1, 6, 6, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 26 48 1 48 1 54 2 pcp089_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od26_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od26_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 26
        54 2 48 1) :=
  pcp089_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp089_od26_s0_boxes rfl pcp089_od26_s0_ok

theorem pcp089_od27_s0_0 :
    pcp089_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_1 :
    pcp089_odBoxOk 27
      ⟨57, 58, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_2 :
    pcp089_odBoxOk 27
      ⟨29, 30, 1, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_3 :
    pcp089_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_4 :
    pcp089_odBoxOk 27
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_5 :
    pcp089_odBoxOk 27
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_6 :
    pcp089_odBoxOk 27
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_7 :
    pcp089_odBoxOk 27
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_8 :
    pcp089_odBoxOk 27
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_9 :
    pcp089_odBoxOk 27
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_10 :
    pcp089_odBoxOk 27
      ⟨37, 39, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_11 :
    pcp089_odBoxOk 27
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_12 :
    pcp089_odBoxOk 27
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_13 :
    pcp089_odBoxOk 27
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_14 :
    pcp089_odBoxOk 27
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od27_s0_15 :
    pcp089_odBoxOk 27
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨57, 58, 2, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 9, 0, false⟩,
   ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩,
   ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 7, 1, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp089_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 27 48 1 96 2 56 2 pcp089_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od27_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od27_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 27
        56 2 96 2) :=
  pcp089_oddSeg 27 56 2 (by decide) 96 2 (by decide)
    pcp089_od27_s0_boxes rfl pcp089_od27_s0_ok

theorem pcp089_od28_s0_0 :
    pcp089_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_1 :
    pcp089_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_2 :
    pcp089_odBoxOk 28
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_3 :
    pcp089_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_4 :
    pcp089_odBoxOk 28
      ⟨32, 34, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_5 :
    pcp089_odBoxOk 28
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_6 :
    pcp089_odBoxOk 28
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_7 :
    pcp089_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_8 :
    pcp089_odBoxOk 28
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_9 :
    pcp089_odBoxOk 28
      ⟨42, 46, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od28_s0_10 :
    pcp089_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 6, 0, true⟩, ⟨59, 60, 2, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 7, 1, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 34, 1, 16, 8, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 46, 1, 6, 6, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 28 48 1 48 1 58 2 pcp089_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od28_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od28_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 28
        58 2 48 1) :=
  pcp089_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp089_od28_s0_boxes rfl pcp089_od28_s0_ok

theorem pcp089_od29_s0_0 :
    pcp089_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_1 :
    pcp089_odBoxOk 29
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_2 :
    pcp089_odBoxOk 29
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_3 :
    pcp089_odBoxOk 29
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_4 :
    pcp089_odBoxOk 29
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_5 :
    pcp089_odBoxOk 29
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_6 :
    pcp089_odBoxOk 29
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_7 :
    pcp089_odBoxOk 29
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_8 :
    pcp089_odBoxOk 29
      ⟨37, 39, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_9 :
    pcp089_odBoxOk 29
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_10 :
    pcp089_odBoxOk 29
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_11 :
    pcp089_odBoxOk 29
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_12 :
    pcp089_odBoxOk 29
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od29_s0_13 :
    pcp089_odBoxOk 29
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨61, 62, 2, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 7, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 7, 1, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp089_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 29 48 1 96 2 60 2 pcp089_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od29_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od29_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 29
        60 2 96 2) :=
  pcp089_oddSeg 29 60 2 (by decide) 96 2 (by decide)
    pcp089_od29_s0_boxes rfl pcp089_od29_s0_ok

theorem pcp089_od30_s0_0 :
    pcp089_odBoxOk 30
      ⟨62, 63, 2, 17, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_1 :
    pcp089_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_2 :
    pcp089_odBoxOk 30
      ⟨32, 33, 1, 16, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_3 :
    pcp089_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_4 :
    pcp089_odBoxOk 30
      ⟨34, 36, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_5 :
    pcp089_odBoxOk 30
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_6 :
    pcp089_odBoxOk 30
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_7 :
    pcp089_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_8 :
    pcp089_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od30_s0_9 :
    pcp089_odBoxOk 30
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp089_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 6, 0, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 12, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 36, 1, 14, 8, 0, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩,
   ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp089_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 30 48 1 48 1 62 2 pcp089_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od30_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od30_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 30
        62 2 48 1) :=
  pcp089_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp089_od30_s0_boxes rfl pcp089_od30_s0_ok

theorem pcp089_od31_s0_0 :
    pcp089_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_1 :
    pcp089_odBoxOk 31
      ⟨65, 66, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_2 :
    pcp089_odBoxOk 31
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_3 :
    pcp089_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_4 :
    pcp089_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_5 :
    pcp089_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_6 :
    pcp089_odBoxOk 31
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_7 :
    pcp089_odBoxOk 31
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_8 :
    pcp089_odBoxOk 31
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_9 :
    pcp089_odBoxOk 31
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_10 :
    pcp089_odBoxOk 31
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od31_s0_11 :
    pcp089_odBoxOk 31
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨65, 66, 2, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 7, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 8, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 31 48 1 48 1 64 2 pcp089_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od31_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od31_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 31
        64 2 48 1) :=
  pcp089_oddSeg 31 64 2 (by decide) 48 1 (by decide)
    pcp089_od31_s0_boxes rfl pcp089_od31_s0_ok

theorem pcp089_od32_s0_0 :
    pcp089_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_1 :
    pcp089_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_2 :
    pcp089_odBoxOk 32
      ⟨34, 35, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_3 :
    pcp089_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_4 :
    pcp089_odBoxOk 32
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_5 :
    pcp089_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_6 :
    pcp089_odBoxOk 32
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_7 :
    pcp089_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od32_s0_8 :
    pcp089_odBoxOk 32
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp089_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 6, 0, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 8, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 38, 1, 12, 7, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp089_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 32 48 1 48 1 66 2 pcp089_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od32_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od32_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 32
        66 2 48 1) :=
  pcp089_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp089_od32_s0_boxes rfl pcp089_od32_s0_ok

theorem pcp089_od33_s0_0 :
    pcp089_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_1 :
    pcp089_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_2 :
    pcp089_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_3 :
    pcp089_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_4 :
    pcp089_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_5 :
    pcp089_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_6 :
    pcp089_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_7 :
    pcp089_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_8 :
    pcp089_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od33_s0_9 :
    pcp089_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨69, 70, 2, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 7, 1, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 33 48 1 48 1 68 2 pcp089_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od33_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od33_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 33
        68 2 48 1) :=
  pcp089_oddSeg 33 68 2 (by decide) 48 1 (by decide)
    pcp089_od33_s0_boxes rfl pcp089_od33_s0_ok

theorem pcp089_od34_s0_0 :
    pcp089_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_1 :
    pcp089_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_2 :
    pcp089_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_3 :
    pcp089_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_4 :
    pcp089_odBoxOk 34
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_5 :
    pcp089_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_6 :
    pcp089_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_7 :
    pcp089_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od34_s0_8 :
    pcp089_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 6, 0, true⟩, ⟨71, 72, 2, 13, 6, 1, false⟩, ⟨36, 37, 1, 12, 8, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 34 48 1 48 1 70 2 pcp089_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od34_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 34
        70 2 48 1) :=
  pcp089_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp089_od34_s0_boxes rfl pcp089_od34_s0_ok

theorem pcp089_od35_s0_0 :
    pcp089_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_1 :
    pcp089_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_2 :
    pcp089_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_3 :
    pcp089_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_4 :
    pcp089_odBoxOk 35
      ⟨39, 41, 1, 9, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_5 :
    pcp089_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_6 :
    pcp089_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_7 :
    pcp089_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od35_s0_8 :
    pcp089_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 9, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp089_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 35 48 1 96 2 72 2 pcp089_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od35_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od35_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 35
        72 2 96 2) :=
  pcp089_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp089_od35_s0_boxes rfl pcp089_od35_s0_ok

theorem pcp089_od36_s0_0 :
    pcp089_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_1 :
    pcp089_odBoxOk 36
      ⟨75, 76, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_2 :
    pcp089_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_3 :
    pcp089_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_4 :
    pcp089_odBoxOk 36
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_5 :
    pcp089_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_6 :
    pcp089_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od36_s0_7 :
    pcp089_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 6, 0, true⟩, ⟨75, 76, 2, 11, 8, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 36 48 1 48 1 74 2 pcp089_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od36_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 36
        74 2 48 1) :=
  pcp089_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp089_od36_s0_boxes rfl pcp089_od36_s0_ok

theorem pcp089_od37_s0_0 :
    pcp089_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_1 :
    pcp089_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_2 :
    pcp089_odBoxOk 37
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_3 :
    pcp089_odBoxOk 37
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_4 :
    pcp089_odBoxOk 37
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_5 :
    pcp089_odBoxOk 37
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_6 :
    pcp089_odBoxOk 37
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od37_s0_7 :
    pcp089_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp089_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 37 48 1 96 2 76 2 pcp089_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od37_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od37_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 37
        76 2 96 2) :=
  pcp089_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp089_od37_s0_boxes rfl pcp089_od37_s0_ok

theorem pcp089_od38_s0_0 :
    pcp089_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od38_s0_1 :
    pcp089_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od38_s0_2 :
    pcp089_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od38_s0_3 :
    pcp089_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od38_s0_4 :
    pcp089_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od38_s0_5 :
    pcp089_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp089_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 6, 0, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp089_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 38 48 1 48 1 78 2 pcp089_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od38_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od38_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 38
        78 2 48 1) :=
  pcp089_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp089_od38_s0_boxes rfl pcp089_od38_s0_ok

theorem pcp089_od39_s0_0 :
    pcp089_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp089_od39_s0_1 :
    pcp089_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od39_s0_2 :
    pcp089_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od39_s0_3 :
    pcp089_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od39_s0_4 :
    pcp089_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp089_od39_s0_5 :
    pcp089_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp089_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp089_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp089_pPos pcp089_pNeg pcp089_pPosCol pcp089_pNegCol
      516 517 1250 1260 1000 39 48 1 48 1 80 2 pcp089_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp089_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp089_od39_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp089_od39_s0 :
    OnRect 516 517 1250 1260 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp089_alpha 48 1 39
        80 2 48 1) :=
  pcp089_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp089_od39_s0_boxes rfl pcp089_od39_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
