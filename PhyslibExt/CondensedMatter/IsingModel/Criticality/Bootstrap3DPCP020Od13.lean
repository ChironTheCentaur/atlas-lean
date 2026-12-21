/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP020Core

/-!
# Parent Odd Continuum Chunk 13 for `[103/200,517/1000]x[127/100,32/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp020_od31_s0_0 :
    pcp020_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_1 :
    pcp020_odBoxOk 31
      ⟨65, 66, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_2 :
    pcp020_odBoxOk 31
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_3 :
    pcp020_odBoxOk 31
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_4 :
    pcp020_odBoxOk 31
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_5 :
    pcp020_odBoxOk 31
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_6 :
    pcp020_odBoxOk 31
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_7 :
    pcp020_odBoxOk 31
      ⟨38, 40, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_8 :
    pcp020_odBoxOk 31
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_9 :
    pcp020_odBoxOk 31
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_10 :
    pcp020_odBoxOk 31
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od31_s0_11 :
    pcp020_odBoxOk 31
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨65, 66, 2, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 7, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 7, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 31 48 1 48 1 64 2 pcp020_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od31_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od31_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 31
        64 2 48 1) :=
  pcp020_oddSeg 31 64 2 (by decide) 48 1 (by decide)
    pcp020_od31_s0_boxes rfl pcp020_od31_s0_ok

theorem pcp020_od32_s0_0 :
    pcp020_odBoxOk 32
      ⟨66, 67, 2, 15, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_1 :
    pcp020_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_2 :
    pcp020_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_3 :
    pcp020_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_4 :
    pcp020_odBoxOk 32
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_5 :
    pcp020_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_6 :
    pcp020_odBoxOk 32
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_7 :
    pcp020_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od32_s0_8 :
    pcp020_odBoxOk 32
      ⟨44, 48, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp020_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 6, 0, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 9, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 38, 1, 12, 7, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 48, 1, 4, 4, 0, false⟩]
theorem pcp020_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 32 48 1 48 1 66 2 pcp020_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od32_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od32_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 32
        66 2 48 1) :=
  pcp020_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp020_od32_s0_boxes rfl pcp020_od32_s0_ok

theorem pcp020_od33_s0_0 :
    pcp020_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_1 :
    pcp020_odBoxOk 33
      ⟨69, 70, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_2 :
    pcp020_odBoxOk 33
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_3 :
    pcp020_odBoxOk 33
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_4 :
    pcp020_odBoxOk 33
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_5 :
    pcp020_odBoxOk 33
      ⟨38, 40, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_6 :
    pcp020_odBoxOk 33
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_7 :
    pcp020_odBoxOk 33
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_8 :
    pcp020_odBoxOk 33
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od33_s0_9 :
    pcp020_odBoxOk 33
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 7, 0, true⟩, ⟨69, 70, 2, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 7, 1, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 33 48 1 48 1 68 2 pcp020_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od33_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od33_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 33
        68 2 48 1) :=
  pcp020_oddSeg 33 68 2 (by decide) 48 1 (by decide)
    pcp020_od33_s0_boxes rfl pcp020_od33_s0_ok

theorem pcp020_od34_s0_0 :
    pcp020_odBoxOk 34
      ⟨70, 71, 2, 13, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_1 :
    pcp020_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_2 :
    pcp020_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_3 :
    pcp020_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_4 :
    pcp020_odBoxOk 34
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_5 :
    pcp020_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_6 :
    pcp020_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_7 :
    pcp020_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od34_s0_8 :
    pcp020_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 6, 0, true⟩, ⟨71, 72, 2, 13, 6, 1, false⟩, ⟨36, 37, 1, 12, 8, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 34 48 1 48 1 70 2 pcp020_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od34_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 34
        70 2 48 1) :=
  pcp020_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp020_od34_s0_boxes rfl pcp020_od34_s0_ok

theorem pcp020_od35_s0_0 :
    pcp020_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_1 :
    pcp020_odBoxOk 35
      ⟨73, 74, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_2 :
    pcp020_odBoxOk 35
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_3 :
    pcp020_odBoxOk 35
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_4 :
    pcp020_odBoxOk 35
      ⟨39, 41, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_5 :
    pcp020_odBoxOk 35
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_6 :
    pcp020_odBoxOk 35
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_7 :
    pcp020_odBoxOk 35
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od35_s0_8 :
    pcp020_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 8, 1, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp020_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 35 48 1 96 2 72 2 pcp020_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od35_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od35_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 35
        72 2 96 2) :=
  pcp020_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp020_od35_s0_boxes rfl pcp020_od35_s0_ok

theorem pcp020_od36_s0_0 :
    pcp020_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_1 :
    pcp020_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_2 :
    pcp020_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_3 :
    pcp020_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_4 :
    pcp020_odBoxOk 36
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_5 :
    pcp020_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_6 :
    pcp020_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od36_s0_7 :
    pcp020_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 6, 0, true⟩, ⟨75, 76, 2, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 36 48 1 48 1 74 2 pcp020_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od36_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 36
        74 2 48 1) :=
  pcp020_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp020_od36_s0_boxes rfl pcp020_od36_s0_ok

theorem pcp020_od37_s0_0 :
    pcp020_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_1 :
    pcp020_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_2 :
    pcp020_odBoxOk 37
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_3 :
    pcp020_odBoxOk 37
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_4 :
    pcp020_odBoxOk 37
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_5 :
    pcp020_odBoxOk 37
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_6 :
    pcp020_odBoxOk 37
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od37_s0_7 :
    pcp020_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp020_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 37 48 1 96 2 76 2 pcp020_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od37_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od37_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 37
        76 2 96 2) :=
  pcp020_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp020_od37_s0_boxes rfl pcp020_od37_s0_ok

theorem pcp020_od38_s0_0 :
    pcp020_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od38_s0_1 :
    pcp020_odBoxOk 38
      ⟨79, 80, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od38_s0_2 :
    pcp020_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od38_s0_3 :
    pcp020_odBoxOk 38
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od38_s0_4 :
    pcp020_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od38_s0_5 :
    pcp020_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp020_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 6, 0, true⟩, ⟨79, 80, 2, 9, 8, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp020_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 38 48 1 48 1 78 2 pcp020_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od38_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od38_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 38
        78 2 48 1) :=
  pcp020_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp020_od38_s0_boxes rfl pcp020_od38_s0_ok

theorem pcp020_od39_s0_0 :
    pcp020_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od39_s0_1 :
    pcp020_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od39_s0_2 :
    pcp020_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od39_s0_3 :
    pcp020_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od39_s0_4 :
    pcp020_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od39_s0_5 :
    pcp020_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 39 48 1 48 1 80 2 pcp020_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od39_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od39_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 39
        80 2 48 1) :=
  pcp020_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp020_od39_s0_boxes rfl pcp020_od39_s0_ok

theorem pcp020_od40_s0_0 :
    pcp020_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od40_s0_1 :
    pcp020_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od40_s0_2 :
    pcp020_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od40_s0_3 :
    pcp020_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od40_s0_4 :
    pcp020_odBoxOk 40
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp020_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 5, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp020_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 40 48 1 48 1 82 2 pcp020_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od40_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od40_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 40
        82 2 48 1) :=
  pcp020_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp020_od40_s0_boxes rfl pcp020_od40_s0_ok

theorem pcp020_od41_s0_0 :
    pcp020_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od41_s0_1 :
    pcp020_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od41_s0_2 :
    pcp020_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od41_s0_3 :
    pcp020_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od41_s0_4 :
    pcp020_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 5, 0, true⟩, ⟨85, 86, 2, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 41 48 1 48 1 84 2 pcp020_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od41_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od41_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 41
        84 2 48 1) :=
  pcp020_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp020_od41_s0_boxes rfl pcp020_od41_s0_ok

theorem pcp020_od42_s0_0 :
    pcp020_odBoxOk 42
      ⟨86, 87, 2, 5, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od42_s0_1 :
    pcp020_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od42_s0_2 :
    pcp020_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od42_s0_3 :
    pcp020_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od42_s0_4 :
    pcp020_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp020_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 4, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp020_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 42 48 1 48 1 86 2 pcp020_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od42_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 42
        86 2 48 1) :=
  pcp020_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp020_od42_s0_boxes rfl pcp020_od42_s0_ok

theorem pcp020_od43_s0_0 :
    pcp020_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od43_s0_1 :
    pcp020_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od43_s0_2 :
    pcp020_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od43_s0_3 :
    pcp020_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp020_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp020_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 43 48 1 48 1 88 2 pcp020_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od43_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od43_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 43
        88 2 48 1) :=
  pcp020_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp020_od43_s0_boxes rfl pcp020_od43_s0_ok

theorem pcp020_od44_s0_0 :
    pcp020_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od44_s0_1 :
    pcp020_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od44_s0_2 :
    pcp020_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od44_s0_3 :
    pcp020_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp020_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp020_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 44 48 1 48 1 90 2 pcp020_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od44_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 44
        90 2 48 1) :=
  pcp020_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp020_od44_s0_boxes rfl pcp020_od44_s0_ok

theorem pcp020_od45_s0_0 :
    pcp020_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od45_s0_1 :
    pcp020_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp020_od45_s0_2 :
    pcp020_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp020_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp020_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 45 48 1 48 1 92 2 pcp020_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od45_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 45
        92 2 48 1) :=
  pcp020_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp020_od45_s0_boxes rfl pcp020_od45_s0_ok

theorem pcp020_od46_s0_0 :
    pcp020_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp020_od46_s0_1 :
    pcp020_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp020_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp020_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp020_pPos pcp020_pNeg pcp020_pPosCol pcp020_pNegCol
      515 517 1270 1280 1000 46 48 1 96 2 94 2 pcp020_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp020_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp020_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp020_od46_s0 :
    OnRect 515 517 1270 1280 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp020_alpha 48 1 46
        94 2 96 2) :=
  pcp020_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp020_od46_s0_boxes rfl pcp020_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
