/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP046Core

/-!
# Parent Odd Continuum Chunk 12 for `[103/200,517/1000]x[351/250,703/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp046_od18_s0_0 :
    pcp046_odBoxOk 18
      ⟨38, 39, 2, 29, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_1 :
    pcp046_odBoxOk 18
      ⟨39, 40, 2, 29, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_2 :
    pcp046_odBoxOk 18
      ⟨40, 41, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_3 :
    pcp046_odBoxOk 18
      ⟨41, 42, 2, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_4 :
    pcp046_odBoxOk 18
      ⟨42, 43, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_5 :
    pcp046_odBoxOk 18
      ⟨43, 44, 2, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_6 :
    pcp046_odBoxOk 18
      ⟨44, 45, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_7 :
    pcp046_odBoxOk 18
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_8 :
    pcp046_odBoxOk 18
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_9 :
    pcp046_odBoxOk 18
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_10 :
    pcp046_odBoxOk 18
      ⟨48, 49, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_11 :
    pcp046_odBoxOk 18
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_12 :
    pcp046_odBoxOk 18
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_13 :
    pcp046_odBoxOk 18
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_14 :
    pcp046_odBoxOk 18
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_15 :
    pcp046_odBoxOk 18
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_16 :
    pcp046_odBoxOk 18
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_17 :
    pcp046_odBoxOk 18
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_18 :
    pcp046_odBoxOk 18
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_19 :
    pcp046_odBoxOk 18
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_20 :
    pcp046_odBoxOk 18
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_21 :
    pcp046_odBoxOk 18
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_22 :
    pcp046_odBoxOk 18
      ⟨71, 75, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_23 :
    pcp046_odBoxOk 18
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_24 :
    pcp046_odBoxOk 18
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_25 :
    pcp046_odBoxOk 18
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_26 :
    pcp046_odBoxOk 18
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od18_s0_27 :
    pcp046_odBoxOk 18
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od18_s0_boxes : List OddFastBox :=
  [⟨38, 39, 2, 29, 8, 3, true⟩, ⟨39, 40, 2, 29, 9, 1, false⟩, ⟨40, 41, 2, 28, 6, 1, false⟩,
   ⟨41, 42, 2, 28, 6, 1, false⟩, ⟨42, 43, 2, 27, 5, 1, false⟩, ⟨43, 44, 2, 27, 5, 1, false⟩,
   ⟨44, 45, 2, 26, 5, 1, false⟩, ⟨45, 46, 2, 26, 7, 0, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 48, 2, 25, 6, 0, false⟩, ⟨48, 49, 2, 24, 5, 0, false⟩, ⟨49, 51, 2, 24, 8, 1, false⟩,
   ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 4, 0, false⟩, ⟨71, 75, 2, 13, 7, 1, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp046_od18_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 18 48 1 96 2 38 2 pcp046_od18_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od18_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od18_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 18
        38 2 96 2) :=
  pcp046_oddSeg 18 38 2 (by decide) 96 2 (by decide)
    pcp046_od18_s0_boxes rfl pcp046_od18_s0_ok

theorem pcp046_od19_s0_0 :
    pcp046_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_1 :
    pcp046_odBoxOk 19
      ⟨41, 42, 2, 28, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_2 :
    pcp046_odBoxOk 19
      ⟨42, 43, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_3 :
    pcp046_odBoxOk 19
      ⟨43, 44, 2, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_4 :
    pcp046_odBoxOk 19
      ⟨22, 23, 1, 26, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_5 :
    pcp046_odBoxOk 19
      ⟨23, 24, 1, 25, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_6 :
    pcp046_odBoxOk 19
      ⟨24, 25, 1, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_7 :
    pcp046_odBoxOk 19
      ⟨25, 26, 1, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_8 :
    pcp046_odBoxOk 19
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_9 :
    pcp046_odBoxOk 19
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_10 :
    pcp046_odBoxOk 19
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_11 :
    pcp046_odBoxOk 19
      ⟨29, 31, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_12 :
    pcp046_odBoxOk 19
      ⟨31, 33, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_13 :
    pcp046_odBoxOk 19
      ⟨33, 35, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_14 :
    pcp046_odBoxOk 19
      ⟨35, 37, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_15 :
    pcp046_odBoxOk 19
      ⟨37, 39, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_16 :
    pcp046_odBoxOk 19
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_17 :
    pcp046_odBoxOk 19
      ⟨41, 45, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od19_s0_18 :
    pcp046_odBoxOk 19
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 1, true⟩, ⟨41, 42, 2, 28, 10, 1, false⟩, ⟨42, 43, 2, 27, 6, 0, false⟩,
   ⟨43, 44, 2, 27, 6, 0, false⟩, ⟨22, 23, 1, 26, 10, 1, false⟩, ⟨23, 24, 1, 25, 11, 0, false⟩,
   ⟨24, 25, 1, 24, 7, 0, false⟩, ⟨25, 26, 1, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩,
   ⟨27, 28, 1, 21, 5, 0, false⟩, ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 31, 1, 19, 7, 0, false⟩,
   ⟨31, 33, 1, 17, 6, 0, false⟩, ⟨33, 35, 1, 15, 6, 0, false⟩, ⟨35, 37, 1, 13, 5, 0, false⟩,
   ⟨37, 39, 1, 11, 5, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 45, 1, 7, 6, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp046_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 19 48 1 48 1 40 2 pcp046_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od19_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od19_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 19
        40 2 48 1) :=
  pcp046_oddSeg 19 40 2 (by decide) 48 1 (by decide)
    pcp046_od19_s0_boxes rfl pcp046_od19_s0_ok

theorem pcp046_od20_s0_0 :
    pcp046_odBoxOk 20
      ⟨42, 43, 2, 27, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_1 :
    pcp046_odBoxOk 20
      ⟨43, 44, 2, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_2 :
    pcp046_odBoxOk 20
      ⟨44, 45, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_3 :
    pcp046_odBoxOk 20
      ⟨45, 46, 2, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_4 :
    pcp046_odBoxOk 20
      ⟨46, 47, 2, 25, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_5 :
    pcp046_odBoxOk 20
      ⟨47, 48, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_6 :
    pcp046_odBoxOk 20
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_7 :
    pcp046_odBoxOk 20
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_8 :
    pcp046_odBoxOk 20
      ⟨50, 51, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_9 :
    pcp046_odBoxOk 20
      ⟨51, 53, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_10 :
    pcp046_odBoxOk 20
      ⟨53, 55, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_11 :
    pcp046_odBoxOk 20
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_12 :
    pcp046_odBoxOk 20
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_13 :
    pcp046_odBoxOk 20
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_14 :
    pcp046_odBoxOk 20
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_15 :
    pcp046_odBoxOk 20
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_16 :
    pcp046_odBoxOk 20
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_17 :
    pcp046_odBoxOk 20
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_18 :
    pcp046_odBoxOk 20
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_19 :
    pcp046_odBoxOk 20
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_20 :
    pcp046_odBoxOk 20
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_21 :
    pcp046_odBoxOk 20
      ⟨75, 79, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_22 :
    pcp046_odBoxOk 20
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_23 :
    pcp046_odBoxOk 20
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_24 :
    pcp046_odBoxOk 20
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od20_s0_25 :
    pcp046_odBoxOk 20
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 7, 3, true⟩, ⟨43, 44, 2, 27, 8, 1, false⟩, ⟨44, 45, 2, 26, 7, 0, false⟩,
   ⟨45, 46, 2, 26, 7, 0, false⟩, ⟨46, 47, 2, 25, 7, 0, false⟩, ⟨47, 48, 2, 25, 6, 0, false⟩,
   ⟨48, 49, 2, 24, 6, 0, false⟩, ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨50, 51, 2, 23, 5, 0, false⟩,
   ⟨51, 53, 2, 23, 8, 1, false⟩, ⟨53, 55, 2, 22, 6, 1, false⟩, ⟨55, 57, 2, 21, 7, 0, false⟩,
   ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 4, 0, false⟩,
   ⟨75, 79, 2, 11, 7, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp046_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 20 48 1 96 2 42 2 pcp046_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od20_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od20_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 20
        42 2 96 2) :=
  pcp046_oddSeg 20 42 2 (by decide) 96 2 (by decide)
    pcp046_od20_s0_boxes rfl pcp046_od20_s0_ok

theorem pcp046_od21_s0_0 :
    pcp046_odBoxOk 21
      ⟨44, 45, 2, 26, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_1 :
    pcp046_odBoxOk 21
      ⟨45, 46, 2, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_2 :
    pcp046_odBoxOk 21
      ⟨46, 47, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_3 :
    pcp046_odBoxOk 21
      ⟨47, 49, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_4 :
    pcp046_odBoxOk 21
      ⟨49, 51, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_5 :
    pcp046_odBoxOk 21
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_6 :
    pcp046_odBoxOk 21
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_7 :
    pcp046_odBoxOk 21
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_8 :
    pcp046_odBoxOk 21
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_9 :
    pcp046_odBoxOk 21
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_10 :
    pcp046_odBoxOk 21
      ⟨61, 65, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_11 :
    pcp046_odBoxOk 21
      ⟨65, 69, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_12 :
    pcp046_odBoxOk 21
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_13 :
    pcp046_odBoxOk 21
      ⟨73, 77, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_14 :
    pcp046_odBoxOk 21
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_15 :
    pcp046_odBoxOk 21
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_16 :
    pcp046_odBoxOk 21
      ⟨85, 93, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od21_s0_17 :
    pcp046_odBoxOk 21
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp046_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 8, 3, true⟩, ⟨45, 46, 2, 26, 8, 1, false⟩, ⟨46, 47, 2, 25, 6, 0, false⟩,
   ⟨47, 49, 2, 25, 8, 1, false⟩, ⟨49, 51, 2, 24, 7, 0, false⟩, ⟨51, 53, 2, 23, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 65, 2, 18, 7, 0, false⟩, ⟨65, 69, 2, 16, 6, 0, false⟩,
   ⟨69, 73, 2, 14, 6, 0, false⟩, ⟨73, 77, 2, 12, 5, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 93, 2, 6, 6, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp046_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 21 48 1 96 2 44 2 pcp046_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od21_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od21_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 21
        44 2 96 2) :=
  pcp046_oddSeg 21 44 2 (by decide) 96 2 (by decide)
    pcp046_od21_s0_boxes rfl pcp046_od21_s0_ok

theorem pcp046_od22_s0_0 :
    pcp046_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_1 :
    pcp046_odBoxOk 22
      ⟨47, 48, 2, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_2 :
    pcp046_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_3 :
    pcp046_odBoxOk 22
      ⟨49, 50, 2, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_4 :
    pcp046_odBoxOk 22
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_5 :
    pcp046_odBoxOk 22
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_6 :
    pcp046_odBoxOk 22
      ⟨52, 53, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_7 :
    pcp046_odBoxOk 22
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_8 :
    pcp046_odBoxOk 22
      ⟨55, 57, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_9 :
    pcp046_odBoxOk 22
      ⟨57, 59, 2, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_10 :
    pcp046_odBoxOk 22
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_11 :
    pcp046_odBoxOk 22
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_12 :
    pcp046_odBoxOk 22
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_13 :
    pcp046_odBoxOk 22
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_14 :
    pcp046_odBoxOk 22
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_15 :
    pcp046_odBoxOk 22
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_16 :
    pcp046_odBoxOk 22
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_17 :
    pcp046_odBoxOk 22
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_18 :
    pcp046_odBoxOk 22
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_19 :
    pcp046_odBoxOk 22
      ⟨77, 81, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_20 :
    pcp046_odBoxOk 22
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_21 :
    pcp046_odBoxOk 22
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_22 :
    pcp046_odBoxOk 22
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od22_s0_23 :
    pcp046_odBoxOk 22
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp046_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 0, true⟩, ⟨47, 48, 2, 25, 7, 1, false⟩, ⟨48, 49, 2, 24, 6, 0, false⟩,
   ⟨49, 50, 2, 24, 6, 0, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩, ⟨51, 52, 2, 23, 6, 0, false⟩,
   ⟨52, 53, 2, 22, 5, 0, false⟩, ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 7, 1, false⟩,
   ⟨57, 59, 2, 20, 8, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 81, 2, 10, 7, 0, false⟩, ⟨81, 85, 2, 8, 6, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp046_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 22 48 1 192 4 46 2 pcp046_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od22_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od22_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 22
        46 2 192 4) :=
  pcp046_oddSeg 22 46 2 (by decide) 192 4 (by decide)
    pcp046_od22_s0_boxes rfl pcp046_od22_s0_ok

theorem pcp046_od23_s0_0 :
    pcp046_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_1 :
    pcp046_odBoxOk 23
      ⟨49, 50, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_2 :
    pcp046_odBoxOk 23
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_3 :
    pcp046_odBoxOk 23
      ⟨51, 53, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_4 :
    pcp046_odBoxOk 23
      ⟨53, 55, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_5 :
    pcp046_odBoxOk 23
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_6 :
    pcp046_odBoxOk 23
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_7 :
    pcp046_odBoxOk 23
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_8 :
    pcp046_odBoxOk 23
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_9 :
    pcp046_odBoxOk 23
      ⟨63, 67, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_10 :
    pcp046_odBoxOk 23
      ⟨67, 71, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_11 :
    pcp046_odBoxOk 23
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_12 :
    pcp046_odBoxOk 23
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_13 :
    pcp046_odBoxOk 23
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_14 :
    pcp046_odBoxOk 23
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_15 :
    pcp046_odBoxOk 23
      ⟨87, 95, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od23_s0_16 :
    pcp046_odBoxOk 23
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp046_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 0, true⟩, ⟨49, 50, 2, 24, 7, 1, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩,
   ⟨51, 53, 2, 23, 8, 0, false⟩, ⟨53, 55, 2, 22, 6, 0, false⟩, ⟨55, 57, 2, 21, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 6, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩,
   ⟨63, 67, 2, 17, 7, 0, false⟩, ⟨67, 71, 2, 15, 6, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩,
   ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 95, 2, 5, 5, 0, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp046_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 23 48 1 96 2 48 2 pcp046_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od23_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od23_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 23
        48 2 96 2) :=
  pcp046_oddSeg 23 48 2 (by decide) 96 2 (by decide)
    pcp046_od23_s0_boxes rfl pcp046_od23_s0_ok

theorem pcp046_od24_s0_0 :
    pcp046_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_1 :
    pcp046_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_2 :
    pcp046_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_3 :
    pcp046_odBoxOk 24
      ⟨53, 55, 2, 22, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_4 :
    pcp046_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_5 :
    pcp046_odBoxOk 24
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_6 :
    pcp046_odBoxOk 24
      ⟨59, 61, 2, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_7 :
    pcp046_odBoxOk 24
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_8 :
    pcp046_odBoxOk 24
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_9 :
    pcp046_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_10 :
    pcp046_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_11 :
    pcp046_odBoxOk 24
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_12 :
    pcp046_odBoxOk 24
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_13 :
    pcp046_odBoxOk 24
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_14 :
    pcp046_odBoxOk 24
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_15 :
    pcp046_odBoxOk 24
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_16 :
    pcp046_odBoxOk 24
      ⟨79, 83, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_17 :
    pcp046_odBoxOk 24
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_18 :
    pcp046_odBoxOk 24
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od24_s0_19 :
    pcp046_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 0, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 9, 1, false⟩, ⟨55, 57, 2, 21, 7, 1, false⟩, ⟨57, 59, 2, 20, 7, 1, false⟩,
   ⟨59, 61, 2, 19, 8, 0, false⟩, ⟨61, 63, 2, 18, 7, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩,
   ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 83, 2, 9, 7, 0, false⟩, ⟨83, 87, 2, 7, 6, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp046_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 24 48 1 96 2 50 2 pcp046_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od24_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od24_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 24
        50 2 96 2) :=
  pcp046_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp046_od24_s0_boxes rfl pcp046_od24_s0_ok

theorem pcp046_od25_s0_0 :
    pcp046_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_1 :
    pcp046_odBoxOk 25
      ⟨53, 54, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_2 :
    pcp046_odBoxOk 25
      ⟨27, 28, 1, 21, 14, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_3 :
    pcp046_odBoxOk 25
      ⟨28, 29, 1, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_4 :
    pcp046_odBoxOk 25
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_5 :
    pcp046_odBoxOk 25
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_6 :
    pcp046_odBoxOk 25
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_7 :
    pcp046_odBoxOk 25
      ⟨32, 34, 1, 16, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_8 :
    pcp046_odBoxOk 25
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_9 :
    pcp046_odBoxOk 25
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_10 :
    pcp046_odBoxOk 25
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_11 :
    pcp046_odBoxOk 25
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_12 :
    pcp046_odBoxOk 25
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od25_s0_13 :
    pcp046_odBoxOk 25
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp046_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨53, 54, 2, 22, 8, 0, false⟩, ⟨27, 28, 1, 21, 14, 0, false⟩,
   ⟨28, 29, 1, 20, 6, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 34, 1, 16, 9, 0, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp046_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 25 48 1 48 1 52 2 pcp046_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od25_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od25_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 25
        52 2 48 1) :=
  pcp046_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp046_od25_s0_boxes rfl pcp046_od25_s0_ok

theorem pcp046_od26_s0_0 :
    pcp046_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_1 :
    pcp046_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_2 :
    pcp046_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_3 :
    pcp046_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_4 :
    pcp046_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_5 :
    pcp046_odBoxOk 26
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_6 :
    pcp046_odBoxOk 26
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_7 :
    pcp046_odBoxOk 26
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_8 :
    pcp046_odBoxOk 26
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_9 :
    pcp046_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_10 :
    pcp046_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_11 :
    pcp046_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_12 :
    pcp046_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_13 :
    pcp046_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_14 :
    pcp046_odBoxOk 26
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_15 :
    pcp046_odBoxOk 26
      ⟨81, 85, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_16 :
    pcp046_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_17 :
    pcp046_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od26_s0_18 :
    pcp046_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp046_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 0, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 5, 0, false⟩,
   ⟨57, 59, 2, 20, 7, 1, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩, ⟨61, 63, 2, 18, 7, 0, false⟩,
   ⟨63, 65, 2, 17, 7, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩, ⟨67, 69, 2, 15, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 6, 1, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp046_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 26 48 1 192 4 54 2 pcp046_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od26_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od26_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 26
        54 2 192 4) :=
  pcp046_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp046_od26_s0_boxes rfl pcp046_od26_s0_ok

theorem pcp046_od27_s0_0 :
    pcp046_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_1 :
    pcp046_odBoxOk 27
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_2 :
    pcp046_odBoxOk 27
      ⟨29, 30, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_3 :
    pcp046_odBoxOk 27
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_4 :
    pcp046_odBoxOk 27
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_5 :
    pcp046_odBoxOk 27
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_6 :
    pcp046_odBoxOk 27
      ⟨33, 35, 1, 15, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_7 :
    pcp046_odBoxOk 27
      ⟨35, 37, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_8 :
    pcp046_odBoxOk 27
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_9 :
    pcp046_odBoxOk 27
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_10 :
    pcp046_odBoxOk 27
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_11 :
    pcp046_odBoxOk 27
      ⟨43, 45, 1, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od27_s0_12 :
    pcp046_odBoxOk 27
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp046_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨57, 58, 2, 20, 7, 0, false⟩, ⟨29, 30, 1, 19, 8, 0, false⟩,
   ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩,
   ⟨33, 35, 1, 15, 9, 0, false⟩, ⟨35, 37, 1, 13, 7, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 4, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp046_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 27 48 1 48 1 56 2 pcp046_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od27_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od27_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 27
        56 2 48 1) :=
  pcp046_oddSeg 27 56 2 (by decide) 48 1 (by decide)
    pcp046_od27_s0_boxes rfl pcp046_od27_s0_ok

theorem pcp046_od28_s0_0 :
    pcp046_odBoxOk 28
      ⟨58, 59, 2, 19, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_1 :
    pcp046_odBoxOk 28
      ⟨59, 60, 2, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_2 :
    pcp046_odBoxOk 28
      ⟨30, 31, 1, 18, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_3 :
    pcp046_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_4 :
    pcp046_odBoxOk 28
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_5 :
    pcp046_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_6 :
    pcp046_odBoxOk 28
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_7 :
    pcp046_odBoxOk 28
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_8 :
    pcp046_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_9 :
    pcp046_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_10 :
    pcp046_odBoxOk 28
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_11 :
    pcp046_odBoxOk 28
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_12 :
    pcp046_odBoxOk 28
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_13 :
    pcp046_odBoxOk 28
      ⟨41, 43, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_14 :
    pcp046_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_15 :
    pcp046_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp046_od28_s0_16 :
    pcp046_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp046_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 6, 0, true⟩, ⟨59, 60, 2, 19, 9, 0, false⟩, ⟨30, 31, 1, 18, 10, 1, false⟩,
   ⟨31, 32, 1, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 7, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 1, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp046_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp046_pPos pcp046_pNeg pcp046_pPosCol pcp046_pNegCol
      515 517 1404 1406 1000 28 48 1 96 2 58 2 pcp046_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp046_od28_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp046_od28_s0 :
    OnRect 515 517 1404 1406 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp046_alpha 48 1 28
        58 2 96 2) :=
  pcp046_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp046_od28_s0_boxes rfl pcp046_od28_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
