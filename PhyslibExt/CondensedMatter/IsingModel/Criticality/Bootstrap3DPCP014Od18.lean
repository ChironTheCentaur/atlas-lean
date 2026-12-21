/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP014Core

/-!
# Parent Odd Continuum Chunk 18 for `[103/200,517/1000]x[129/100,13/10]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp014_od31_s0_0 :
    pcp014_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_1 :
    pcp014_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_2 :
    pcp014_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_3 :
    pcp014_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_4 :
    pcp014_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_5 :
    pcp014_odBoxOk 31
      ⟨137, 141, 4, 14, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_6 :
    pcp014_odBoxOk 31
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_7 :
    pcp014_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_8 :
    pcp014_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_9 :
    pcp014_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_10 :
    pcp014_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_11 :
    pcp014_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_12 :
    pcp014_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_13 :
    pcp014_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_14 :
    pcp014_odBoxOk 31
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_15 :
    pcp014_odBoxOk 31
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od31_s0_16 :
    pcp014_odBoxOk 31
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp014_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 1, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 6, 1, false⟩, ⟨137, 141, 4, 14, 9, 1, false⟩,
   ⟨141, 145, 4, 13, 8, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩, ⟨149, 153, 4, 11, 6, 1, false⟩,
   ⟨153, 157, 4, 10, 6, 1, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 1, false⟩,
   ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp014_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 31 48 1 384 8 64 2 pcp014_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od31_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od31_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 31
        64 2 384 8) :=
  pcp014_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp014_od31_s0_boxes rfl pcp014_od31_s0_ok

theorem pcp014_od32_s0_0 :
    pcp014_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_1 :
    pcp014_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_2 :
    pcp014_odBoxOk 32
      ⟨34, 35, 1, 14, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_3 :
    pcp014_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_4 :
    pcp014_odBoxOk 32
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_5 :
    pcp014_odBoxOk 32
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_6 :
    pcp014_odBoxOk 32
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_7 :
    pcp014_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_8 :
    pcp014_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_9 :
    pcp014_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_10 :
    pcp014_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_11 :
    pcp014_odBoxOk 32
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_12 :
    pcp014_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od32_s0_13 :
    pcp014_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp014_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 11, 1, false⟩,
   ⟨35, 36, 1, 13, 6, 1, false⟩, ⟨36, 37, 1, 12, 7, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 6, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 1, false⟩, ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp014_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 32 48 1 48 1 66 2 pcp014_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od32_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 32
        66 2 48 1) :=
  pcp014_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp014_od32_s0_boxes rfl pcp014_od32_s0_ok

theorem pcp014_od33_s0_0 :
    pcp014_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_1 :
    pcp014_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_2 :
    pcp014_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_3 :
    pcp014_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_4 :
    pcp014_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_5 :
    pcp014_odBoxOk 33
      ⟨147, 151, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_6 :
    pcp014_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_7 :
    pcp014_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_8 :
    pcp014_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_9 :
    pcp014_odBoxOk 33
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_10 :
    pcp014_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_11 :
    pcp014_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_12 :
    pcp014_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_13 :
    pcp014_odBoxOk 33
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od33_s0_14 :
    pcp014_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp014_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 3, true⟩, ⟨138, 139, 4, 14, 5, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 6, 1, false⟩, ⟨143, 147, 4, 13, 8, 1, false⟩, ⟨147, 151, 4, 12, 8, 1, false⟩,
   ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩, ⟨159, 163, 4, 9, 6, 1, false⟩,
   ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 187, 4, 4, 4, 1, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp014_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 33 48 1 192 4 68 2 pcp014_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od33_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od33_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 33
        68 2 192 4) :=
  pcp014_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp014_od33_s0_boxes rfl pcp014_od33_s0_ok

theorem pcp014_od34_s0_0 :
    pcp014_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_1 :
    pcp014_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_2 :
    pcp014_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_3 :
    pcp014_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_4 :
    pcp014_odBoxOk 34
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_5 :
    pcp014_odBoxOk 34
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_6 :
    pcp014_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_7 :
    pcp014_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_8 :
    pcp014_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_9 :
    pcp014_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_10 :
    pcp014_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od34_s0_11 :
    pcp014_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp014_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 4, true⟩, ⟨71, 72, 2, 13, 6, 1, false⟩, ⟨36, 37, 1, 12, 9, 1, false⟩,
   ⟨37, 38, 1, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 1, false⟩, ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp014_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 34 48 1 48 1 70 2 pcp014_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od34_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od34_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 34
        70 2 48 1) :=
  pcp014_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp014_od34_s0_boxes rfl pcp014_od34_s0_ok

theorem pcp014_od35_s0_0 :
    pcp014_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_1 :
    pcp014_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_2 :
    pcp014_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_3 :
    pcp014_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_4 :
    pcp014_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_5 :
    pcp014_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_6 :
    pcp014_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_7 :
    pcp014_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_8 :
    pcp014_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_9 :
    pcp014_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_10 :
    pcp014_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_11 :
    pcp014_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_12 :
    pcp014_odBoxOk 35
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od35_s0_13 :
    pcp014_odBoxOk 35
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 0, true⟩, ⟨146, 147, 4, 12, 5, 1, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩,
   ⟨149, 151, 4, 11, 6, 1, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 191, 4, 3, 3, 1, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp014_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 35 48 1 192 4 72 2 pcp014_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od35_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 35
        72 2 192 4) :=
  pcp014_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp014_od35_s0_boxes rfl pcp014_od35_s0_ok

theorem pcp014_od36_s0_0 :
    pcp014_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_1 :
    pcp014_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_2 :
    pcp014_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_3 :
    pcp014_odBoxOk 36
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_4 :
    pcp014_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_5 :
    pcp014_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_6 :
    pcp014_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_7 :
    pcp014_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_8 :
    pcp014_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_9 :
    pcp014_odBoxOk 36
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od36_s0_10 :
    pcp014_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨75, 76, 2, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 7, 1, false⟩,
   ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp014_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 36 48 1 48 1 74 2 pcp014_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od36_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od36_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 36
        74 2 48 1) :=
  pcp014_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp014_od36_s0_boxes rfl pcp014_od36_s0_ok

theorem pcp014_od37_s0_0 :
    pcp014_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_1 :
    pcp014_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_2 :
    pcp014_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_3 :
    pcp014_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_4 :
    pcp014_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_5 :
    pcp014_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_6 :
    pcp014_odBoxOk 37
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_7 :
    pcp014_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_8 :
    pcp014_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_9 :
    pcp014_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_10 :
    pcp014_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od37_s0_11 :
    pcp014_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp014_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 0, true⟩, ⟨154, 155, 4, 10, 5, 1, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩,
   ⟨157, 159, 4, 9, 6, 1, false⟩, ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 7, 1, false⟩,
   ⟨167, 171, 4, 7, 6, 1, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp014_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 37 48 1 192 4 76 2 pcp014_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od37_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 37
        76 2 192 4) :=
  pcp014_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp014_od37_s0_boxes rfl pcp014_od37_s0_ok

theorem pcp014_od38_s0_0 :
    pcp014_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_1 :
    pcp014_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_2 :
    pcp014_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_3 :
    pcp014_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_4 :
    pcp014_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_5 :
    pcp014_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_6 :
    pcp014_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_7 :
    pcp014_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od38_s0_8 :
    pcp014_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 4, true⟩, ⟨79, 80, 2, 9, 6, 1, false⟩, ⟨40, 41, 1, 8, 7, 1, false⟩,
   ⟨41, 42, 1, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 47, 1, 3, 3, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp014_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 38 48 1 48 1 78 2 pcp014_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od38_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od38_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 38
        78 2 48 1) :=
  pcp014_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp014_od38_s0_boxes rfl pcp014_od38_s0_ok

theorem pcp014_od39_s0_0 :
    pcp014_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_1 :
    pcp014_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_2 :
    pcp014_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_3 :
    pcp014_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_4 :
    pcp014_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_5 :
    pcp014_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_6 :
    pcp014_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_7 :
    pcp014_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_8 :
    pcp014_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od39_s0_9 :
    pcp014_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 7, 0, true⟩, ⟨162, 163, 4, 8, 5, 1, false⟩, ⟨163, 165, 4, 8, 6, 1, false⟩,
   ⟨165, 169, 4, 7, 7, 1, false⟩, ⟨169, 173, 4, 6, 6, 1, false⟩, ⟨173, 177, 4, 5, 5, 1, false⟩,
   ⟨177, 181, 4, 4, 4, 1, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp014_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 39 48 1 384 8 80 2 pcp014_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od39_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 39
        80 2 384 8) :=
  pcp014_oddSeg 39 80 2 (by decide) 384 8 (by decide)
    pcp014_od39_s0_boxes rfl pcp014_od39_s0_ok

theorem pcp014_od40_s0_0 :
    pcp014_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp014_od40_s0_1 :
    pcp014_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od40_s0_2 :
    pcp014_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od40_s0_3 :
    pcp014_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od40_s0_4 :
    pcp014_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od40_s0_5 :
    pcp014_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od40_s0_6 :
    pcp014_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp014_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 4, true⟩, ⟨83, 84, 2, 7, 6, 1, false⟩, ⟨42, 43, 1, 6, 6, 1, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp014_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 40 48 1 48 1 82 2 pcp014_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od40_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 40
        82 2 48 1) :=
  pcp014_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp014_od40_s0_boxes rfl pcp014_od40_s0_ok

theorem pcp014_od41_s0_0 :
    pcp014_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_1 :
    pcp014_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_2 :
    pcp014_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_3 :
    pcp014_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_4 :
    pcp014_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_5 :
    pcp014_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_6 :
    pcp014_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od41_s0_7 :
    pcp014_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 1, false⟩, ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 1, false⟩,
   ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp014_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 41 48 1 192 4 84 2 pcp014_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od41_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 41
        84 2 192 4) :=
  pcp014_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp014_od41_s0_boxes rfl pcp014_od41_s0_ok

theorem pcp014_od42_s0_0 :
    pcp014_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp014_od42_s0_1 :
    pcp014_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od42_s0_2 :
    pcp014_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp014_od42_s0_3 :
    pcp014_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od42_s0_4 :
    pcp014_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp014_od42_s0_5 :
    pcp014_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp014_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp014_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp014_pPos pcp014_pNeg pcp014_pPosCol pcp014_pNegCol
      515 517 1290 1300 1000 42 48 1 48 1 86 2 pcp014_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp014_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp014_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp014_od42_s0 :
    OnRect 515 517 1290 1300 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp014_alpha 48 1 42
        86 2 48 1) :=
  pcp014_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp014_od42_s0_boxes rfl pcp014_od42_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
