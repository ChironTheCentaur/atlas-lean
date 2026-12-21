/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP122Core

/-!
# Parent Odd Continuum Chunk 14 for `[64/125,1027/2000]x[1071/800,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp122_od30_s0_0 :
    pcp122_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_1 :
    pcp122_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_2 :
    pcp122_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_3 :
    pcp122_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_4 :
    pcp122_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_5 :
    pcp122_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_6 :
    pcp122_odBoxOk 30
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_7 :
    pcp122_odBoxOk 30
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_8 :
    pcp122_odBoxOk 30
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_9 :
    pcp122_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_10 :
    pcp122_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od30_s0_11 :
    pcp122_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 9, 0, true⟩, ⟨63, 64, 2, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 8, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 7, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp122_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 30 48 1 48 1 62 2 pcp122_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od30_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od30_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 30
        62 2 48 1) :=
  pcp122_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp122_od30_s0_boxes rfl pcp122_od30_s0_ok

theorem pcp122_od31_s0_0 :
    pcp122_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_1 :
    pcp122_odBoxOk 31
      ⟨65, 66, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_2 :
    pcp122_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_3 :
    pcp122_odBoxOk 31
      ⟨67, 69, 2, 15, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_4 :
    pcp122_odBoxOk 31
      ⟨69, 71, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_5 :
    pcp122_odBoxOk 31
      ⟨71, 73, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_6 :
    pcp122_odBoxOk 31
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_7 :
    pcp122_odBoxOk 31
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_8 :
    pcp122_odBoxOk 31
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_9 :
    pcp122_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_10 :
    pcp122_odBoxOk 31
      ⟨81, 85, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_11 :
    pcp122_odBoxOk 31
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_12 :
    pcp122_odBoxOk 31
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od31_s0_13 :
    pcp122_odBoxOk 31
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨65, 66, 2, 16, 8, 1, false⟩, ⟨66, 67, 2, 15, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 9, 0, false⟩, ⟨69, 71, 2, 14, 7, 0, false⟩, ⟨71, 73, 2, 13, 7, 0, false⟩,
   ⟨73, 75, 2, 12, 7, 0, false⟩, ⟨75, 77, 2, 11, 6, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 85, 2, 8, 8, 0, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp122_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 31 48 1 192 4 64 2 pcp122_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od31_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od31_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 31
        64 2 192 4) :=
  pcp122_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp122_od31_s0_boxes rfl pcp122_od31_s0_ok

theorem pcp122_od32_s0_0 :
    pcp122_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_1 :
    pcp122_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_2 :
    pcp122_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_3 :
    pcp122_odBoxOk 32
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_4 :
    pcp122_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_5 :
    pcp122_odBoxOk 32
      ⟨37, 39, 1, 11, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_6 :
    pcp122_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_7 :
    pcp122_odBoxOk 32
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_8 :
    pcp122_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_9 :
    pcp122_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od32_s0_10 :
    pcp122_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 0, true⟩, ⟨67, 68, 2, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 7, 0, false⟩,
   ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 11, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp122_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 32 48 1 96 2 66 2 pcp122_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od32_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od32_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 32
        66 2 96 2) :=
  pcp122_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp122_od32_s0_boxes rfl pcp122_od32_s0_ok

theorem pcp122_od33_s0_0 :
    pcp122_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_1 :
    pcp122_odBoxOk 33
      ⟨69, 70, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_2 :
    pcp122_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_3 :
    pcp122_odBoxOk 33
      ⟨71, 73, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_4 :
    pcp122_odBoxOk 33
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_5 :
    pcp122_odBoxOk 33
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_6 :
    pcp122_odBoxOk 33
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_7 :
    pcp122_odBoxOk 33
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_8 :
    pcp122_odBoxOk 33
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_9 :
    pcp122_odBoxOk 33
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_10 :
    pcp122_odBoxOk 33
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_11 :
    pcp122_odBoxOk 33
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od33_s0_12 :
    pcp122_odBoxOk 33
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨69, 70, 2, 14, 8, 1, false⟩, ⟨70, 71, 2, 13, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 8, 0, false⟩, ⟨73, 75, 2, 12, 7, 0, false⟩, ⟨75, 77, 2, 11, 6, 0, false⟩,
   ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp122_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 33 48 1 192 4 68 2 pcp122_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od33_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od33_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 33
        68 2 192 4) :=
  pcp122_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp122_od33_s0_boxes rfl pcp122_od33_s0_ok

theorem pcp122_od34_s0_0 :
    pcp122_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_1 :
    pcp122_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_2 :
    pcp122_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_3 :
    pcp122_odBoxOk 34
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_4 :
    pcp122_odBoxOk 34
      ⟨38, 40, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_5 :
    pcp122_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_6 :
    pcp122_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_7 :
    pcp122_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od34_s0_8 :
    pcp122_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 0, true⟩, ⟨71, 72, 2, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 7, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 9, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp122_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 34 48 1 48 1 70 2 pcp122_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od34_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 34
        70 2 48 1) :=
  pcp122_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp122_od34_s0_boxes rfl pcp122_od34_s0_ok

theorem pcp122_od35_s0_0 :
    pcp122_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_1 :
    pcp122_odBoxOk 35
      ⟨73, 74, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_2 :
    pcp122_odBoxOk 35
      ⟨74, 75, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_3 :
    pcp122_odBoxOk 35
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_4 :
    pcp122_odBoxOk 35
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_5 :
    pcp122_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_6 :
    pcp122_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_7 :
    pcp122_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_8 :
    pcp122_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_9 :
    pcp122_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_10 :
    pcp122_odBoxOk 35
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od35_s0_11 :
    pcp122_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 7, 1, false⟩, ⟨74, 75, 2, 11, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 7, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩,
   ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 93, 2, 4, 4, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp122_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 35 48 1 96 2 72 2 pcp122_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od35_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od35_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 35
        72 2 96 2) :=
  pcp122_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp122_od35_s0_boxes rfl pcp122_od35_s0_ok

theorem pcp122_od36_s0_0 :
    pcp122_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_1 :
    pcp122_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_2 :
    pcp122_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_3 :
    pcp122_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_4 :
    pcp122_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_5 :
    pcp122_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_6 :
    pcp122_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od36_s0_7 :
    pcp122_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 7, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp122_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 36 48 1 48 1 74 2 pcp122_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od36_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 36
        74 2 48 1) :=
  pcp122_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp122_od36_s0_boxes rfl pcp122_od36_s0_ok

theorem pcp122_od37_s0_0 :
    pcp122_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_1 :
    pcp122_odBoxOk 37
      ⟨77, 78, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_2 :
    pcp122_odBoxOk 37
      ⟨78, 79, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_3 :
    pcp122_odBoxOk 37
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_4 :
    pcp122_odBoxOk 37
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_5 :
    pcp122_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_6 :
    pcp122_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_7 :
    pcp122_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_8 :
    pcp122_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_9 :
    pcp122_odBoxOk 37
      ⟨91, 95, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od37_s0_10 :
    pcp122_odBoxOk 37
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 7, 1, false⟩, ⟨78, 79, 2, 9, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 95, 2, 3, 3, 1, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp122_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 37 48 1 96 2 76 2 pcp122_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od37_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 37
        76 2 96 2) :=
  pcp122_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp122_od37_s0_boxes rfl pcp122_od37_s0_ok

theorem pcp122_od38_s0_0 :
    pcp122_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od38_s0_1 :
    pcp122_odBoxOk 38
      ⟨79, 80, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od38_s0_2 :
    pcp122_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od38_s0_3 :
    pcp122_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od38_s0_4 :
    pcp122_odBoxOk 38
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od38_s0_5 :
    pcp122_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od38_s0_6 :
    pcp122_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 0, true⟩, ⟨79, 80, 2, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp122_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 38 48 1 48 1 78 2 pcp122_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od38_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 38
        78 2 48 1) :=
  pcp122_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp122_od38_s0_boxes rfl pcp122_od38_s0_ok

theorem pcp122_od39_s0_0 :
    pcp122_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_1 :
    pcp122_odBoxOk 39
      ⟨81, 82, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_2 :
    pcp122_odBoxOk 39
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_3 :
    pcp122_odBoxOk 39
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_4 :
    pcp122_odBoxOk 39
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_5 :
    pcp122_odBoxOk 39
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_6 :
    pcp122_odBoxOk 39
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_7 :
    pcp122_odBoxOk 39
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od39_s0_8 :
    pcp122_odBoxOk 39
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 6, 1, false⟩, ⟨41, 42, 1, 7, 7, 1, false⟩,
   ⟨42, 43, 1, 6, 6, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp122_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 39 48 1 48 1 80 2 pcp122_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od39_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 39
        80 2 48 1) :=
  pcp122_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp122_od39_s0_boxes rfl pcp122_od39_s0_ok

theorem pcp122_od40_s0_0 :
    pcp122_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od40_s0_1 :
    pcp122_odBoxOk 40
      ⟨83, 84, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od40_s0_2 :
    pcp122_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od40_s0_3 :
    pcp122_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od40_s0_4 :
    pcp122_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od40_s0_5 :
    pcp122_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp122_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 6, 0, true⟩, ⟨83, 84, 2, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp122_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 40 48 1 96 2 82 2 pcp122_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od40_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 40
        82 2 96 2) :=
  pcp122_oddSeg 40 82 2 (by decide) 96 2 (by decide)
    pcp122_od40_s0_boxes rfl pcp122_od40_s0_ok

theorem pcp122_od41_s0_0 :
    pcp122_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od41_s0_1 :
    pcp122_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od41_s0_2 :
    pcp122_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od41_s0_3 :
    pcp122_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od41_s0_4 :
    pcp122_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od41_s0_5 :
    pcp122_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od41_s0_6 :
    pcp122_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 5, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp122_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 41 48 1 48 1 84 2 pcp122_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od41_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 41
        84 2 48 1) :=
  pcp122_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp122_od41_s0_boxes rfl pcp122_od41_s0_ok

theorem pcp122_od42_s0_0 :
    pcp122_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od42_s0_1 :
    pcp122_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od42_s0_2 :
    pcp122_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od42_s0_3 :
    pcp122_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od42_s0_4 :
    pcp122_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp122_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 42 48 1 48 1 86 2 pcp122_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od42_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 42
        86 2 48 1) :=
  pcp122_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp122_od42_s0_boxes rfl pcp122_od42_s0_ok

theorem pcp122_od43_s0_0 :
    pcp122_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od43_s0_1 :
    pcp122_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp122_od43_s0_2 :
    pcp122_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od43_s0_3 :
    pcp122_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od43_s0_4 :
    pcp122_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp122_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 43 48 1 48 1 88 2 pcp122_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od43_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 43
        88 2 48 1) :=
  pcp122_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp122_od43_s0_boxes rfl pcp122_od43_s0_ok

theorem pcp122_od44_s0_0 :
    pcp122_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od44_s0_1 :
    pcp122_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od44_s0_2 :
    pcp122_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od44_s0_3 :
    pcp122_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp122_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 44 48 1 48 1 90 2 pcp122_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od44_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 44
        90 2 48 1) :=
  pcp122_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp122_od44_s0_boxes rfl pcp122_od44_s0_ok

theorem pcp122_od45_s0_0 :
    pcp122_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od45_s0_1 :
    pcp122_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp122_od45_s0_2 :
    pcp122_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp122_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 45 48 1 48 1 92 2 pcp122_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od45_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 45
        92 2 48 1) :=
  pcp122_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp122_od45_s0_boxes rfl pcp122_od45_s0_ok

theorem pcp122_od46_s0_0 :
    pcp122_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp122_od46_s0_1 :
    pcp122_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp122_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp122_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp122_pPos pcp122_pNeg pcp122_pPosCol pcp122_pNegCol
      2048 2054 5355 5370 4000 46 48 1 96 2 94 2 pcp122_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp122_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp122_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp122_od46_s0 :
    OnRect 2048 2054 5355 5370 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp122_alpha 48 1 46
        94 2 96 2) :=
  pcp122_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp122_od46_s0_boxes rfl pcp122_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
