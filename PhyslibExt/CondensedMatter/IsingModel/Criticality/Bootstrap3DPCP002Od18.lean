/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 18 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od31_s0_0 :
    pcp002_odBoxOk 31
      ⟨64, 65, 2, 16, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_1 :
    pcp002_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_2 :
    pcp002_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_3 :
    pcp002_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_4 :
    pcp002_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_5 :
    pcp002_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_6 :
    pcp002_odBoxOk 31
      ⟨139, 143, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_7 :
    pcp002_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_8 :
    pcp002_odBoxOk 31
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_9 :
    pcp002_odBoxOk 31
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_10 :
    pcp002_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_11 :
    pcp002_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_12 :
    pcp002_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_13 :
    pcp002_odBoxOk 31
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_14 :
    pcp002_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_15 :
    pcp002_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_16 :
    pcp002_odBoxOk 31
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od31_s0_17 :
    pcp002_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 10, 1, true⟩, ⟨130, 131, 4, 16, 6, 1, false⟩, ⟨131, 133, 4, 16, 8, 1, false⟩,
   ⟨133, 135, 4, 15, 7, 1, false⟩, ⟨135, 137, 4, 15, 6, 1, false⟩, ⟨137, 139, 4, 14, 6, 1, false⟩,
   ⟨139, 143, 4, 14, 8, 1, false⟩, ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 8, 0, false⟩,
   ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 187, 4, 4, 4, 1, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 31 48 1 192 4 64 2 pcp002_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od31_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od31_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 31
        64 2 192 4) :=
  pcp002_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp002_od31_s0_boxes rfl pcp002_od31_s0_ok

theorem pcp002_od32_s0_0 :
    pcp002_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_1 :
    pcp002_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_2 :
    pcp002_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_3 :
    pcp002_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_4 :
    pcp002_odBoxOk 32
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_5 :
    pcp002_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_6 :
    pcp002_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_7 :
    pcp002_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_8 :
    pcp002_odBoxOk 32
      ⟨147, 149, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_9 :
    pcp002_odBoxOk 32
      ⟨149, 153, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_10 :
    pcp002_odBoxOk 32
      ⟨153, 157, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_11 :
    pcp002_odBoxOk 32
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_12 :
    pcp002_odBoxOk 32
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_13 :
    pcp002_odBoxOk 32
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_14 :
    pcp002_odBoxOk 32
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_15 :
    pcp002_odBoxOk 32
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_16 :
    pcp002_odBoxOk 32
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_17 :
    pcp002_odBoxOk 32
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od32_s0_18 :
    pcp002_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨134, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 7, 1, false⟩,
   ⟨137, 139, 4, 14, 7, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩, ⟨141, 143, 4, 13, 6, 1, false⟩,
   ⟨143, 145, 4, 13, 6, 1, false⟩, ⟨145, 147, 4, 12, 6, 1, false⟩, ⟨147, 149, 4, 12, 5, 1, false⟩,
   ⟨149, 153, 4, 11, 8, 1, false⟩, ⟨153, 157, 4, 10, 7, 1, false⟩, ⟨157, 161, 4, 9, 8, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 32 48 1 192 4 66 2 pcp002_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od32_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od32_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 32
        66 2 192 4) :=
  pcp002_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp002_od32_s0_boxes rfl pcp002_od32_s0_ok

theorem pcp002_od33_s0_0 :
    pcp002_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_1 :
    pcp002_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_2 :
    pcp002_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_3 :
    pcp002_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_4 :
    pcp002_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_5 :
    pcp002_odBoxOk 33
      ⟨145, 149, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_6 :
    pcp002_odBoxOk 33
      ⟨149, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_7 :
    pcp002_odBoxOk 33
      ⟨153, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_8 :
    pcp002_odBoxOk 33
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_9 :
    pcp002_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_10 :
    pcp002_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_11 :
    pcp002_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_12 :
    pcp002_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_13 :
    pcp002_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_14 :
    pcp002_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od33_s0_15 :
    pcp002_odBoxOk 33
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 1, true⟩, ⟨138, 139, 4, 14, 6, 1, false⟩, ⟨139, 141, 4, 14, 7, 1, false⟩,
   ⟨141, 143, 4, 13, 6, 1, false⟩, ⟨143, 145, 4, 13, 6, 1, false⟩, ⟨145, 149, 4, 12, 8, 1, false⟩,
   ⟨149, 153, 4, 11, 7, 1, false⟩, ⟨153, 157, 4, 10, 8, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 33 48 1 192 4 68 2 pcp002_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od33_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 33
        68 2 192 4) :=
  pcp002_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp002_od33_s0_boxes rfl pcp002_od33_s0_ok

theorem pcp002_od34_s0_0 :
    pcp002_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_1 :
    pcp002_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_2 :
    pcp002_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_3 :
    pcp002_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_4 :
    pcp002_odBoxOk 34
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_5 :
    pcp002_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_6 :
    pcp002_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_7 :
    pcp002_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_8 :
    pcp002_odBoxOk 34
      ⟨155, 159, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_9 :
    pcp002_odBoxOk 34
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_10 :
    pcp002_odBoxOk 34
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_11 :
    pcp002_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_12 :
    pcp002_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_13 :
    pcp002_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_14 :
    pcp002_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_15 :
    pcp002_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od34_s0_16 :
    pcp002_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 4, true⟩, ⟨142, 143, 4, 13, 6, 1, false⟩, ⟨143, 145, 4, 13, 7, 1, false⟩,
   ⟨145, 147, 4, 12, 7, 1, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩, ⟨149, 151, 4, 11, 6, 1, false⟩,
   ⟨151, 153, 4, 11, 6, 1, false⟩, ⟨153, 155, 4, 10, 6, 1, false⟩, ⟨155, 159, 4, 10, 8, 1, false⟩,
   ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 34 48 1 192 4 70 2 pcp002_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od34_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od34_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 34
        70 2 192 4) :=
  pcp002_oddSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp002_od34_s0_boxes rfl pcp002_od34_s0_ok

theorem pcp002_od35_s0_0 :
    pcp002_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_1 :
    pcp002_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_2 :
    pcp002_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_3 :
    pcp002_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_4 :
    pcp002_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_5 :
    pcp002_odBoxOk 35
      ⟨153, 157, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_6 :
    pcp002_odBoxOk 35
      ⟨157, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_7 :
    pcp002_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_8 :
    pcp002_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_9 :
    pcp002_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_10 :
    pcp002_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_11 :
    pcp002_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_12 :
    pcp002_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od35_s0_13 :
    pcp002_odBoxOk 35
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 1, true⟩, ⟨146, 147, 4, 12, 6, 1, false⟩, ⟨147, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 151, 4, 11, 6, 1, false⟩, ⟨151, 153, 4, 11, 6, 1, false⟩, ⟨153, 157, 4, 10, 8, 1, false⟩,
   ⟨157, 161, 4, 9, 7, 1, false⟩, ⟨161, 165, 4, 8, 7, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 35 48 1 192 4 72 2 pcp002_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od35_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 35
        72 2 192 4) :=
  pcp002_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp002_od35_s0_boxes rfl pcp002_od35_s0_ok

theorem pcp002_od36_s0_0 :
    pcp002_odBoxOk 36
      ⟨74, 75, 2, 11, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_1 :
    pcp002_odBoxOk 36
      ⟨150, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_2 :
    pcp002_odBoxOk 36
      ⟨151, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_3 :
    pcp002_odBoxOk 36
      ⟨153, 155, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_4 :
    pcp002_odBoxOk 36
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_5 :
    pcp002_odBoxOk 36
      ⟨157, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_6 :
    pcp002_odBoxOk 36
      ⟨159, 161, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_7 :
    pcp002_odBoxOk 36
      ⟨161, 165, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_8 :
    pcp002_odBoxOk 36
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_9 :
    pcp002_odBoxOk 36
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_10 :
    pcp002_odBoxOk 36
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_11 :
    pcp002_odBoxOk 36
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_12 :
    pcp002_odBoxOk 36
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_13 :
    pcp002_odBoxOk 36
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od36_s0_14 :
    pcp002_odBoxOk 36
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp002_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 11, 1, true⟩, ⟨150, 151, 4, 11, 6, 1, false⟩, ⟨151, 153, 4, 11, 7, 1, false⟩,
   ⟨153, 155, 4, 10, 6, 1, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩, ⟨157, 159, 4, 9, 6, 1, false⟩,
   ⟨159, 161, 4, 9, 6, 1, false⟩, ⟨161, 165, 4, 8, 8, 1, false⟩, ⟨165, 169, 4, 7, 7, 1, false⟩,
   ⟨169, 173, 4, 6, 6, 1, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp002_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 36 48 1 384 8 74 2 pcp002_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od36_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od36_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 36
        74 2 384 8) :=
  pcp002_oddSeg 36 74 2 (by decide) 384 8 (by decide)
    pcp002_od36_s0_boxes rfl pcp002_od36_s0_ok

theorem pcp002_od37_s0_0 :
    pcp002_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_1 :
    pcp002_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_2 :
    pcp002_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_3 :
    pcp002_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_4 :
    pcp002_odBoxOk 37
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_5 :
    pcp002_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_6 :
    pcp002_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_7 :
    pcp002_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_8 :
    pcp002_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_9 :
    pcp002_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_10 :
    pcp002_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od37_s0_11 :
    pcp002_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 1, true⟩, ⟨154, 155, 4, 10, 6, 1, false⟩, ⟨155, 157, 4, 10, 7, 1, false⟩,
   ⟨157, 159, 4, 9, 6, 1, false⟩, ⟨159, 163, 4, 9, 8, 1, false⟩, ⟨163, 167, 4, 8, 7, 1, false⟩,
   ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 37 48 1 192 4 76 2 pcp002_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od37_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 37
        76 2 192 4) :=
  pcp002_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp002_od37_s0_boxes rfl pcp002_od37_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
