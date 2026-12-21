/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP131Core

/-!
# Parent Odd Continuum Chunk 14 for `[64/125,2051/4000]x[273/200,2187/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp131_od31_s0_0 :
    pcp131_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_1 :
    pcp131_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_2 :
    pcp131_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_3 :
    pcp131_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_4 :
    pcp131_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_5 :
    pcp131_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_6 :
    pcp131_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_7 :
    pcp131_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_8 :
    pcp131_odBoxOk 31
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_9 :
    pcp131_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_10 :
    pcp131_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_11 :
    pcp131_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_12 :
    pcp131_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_13 :
    pcp131_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_14 :
    pcp131_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_15 :
    pcp131_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_16 :
    pcp131_odBoxOk 31
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od31_s0_17 :
    pcp131_odBoxOk 31
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨130, 131, 4, 16, 5, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 191, 4, 3, 3, 0, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp131_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 31 48 1 192 4 64 2 pcp131_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od31_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od31_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 31
        64 2 192 4) :=
  pcp131_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp131_od31_s0_boxes rfl pcp131_od31_s0_ok

theorem pcp131_od32_s0_0 :
    pcp131_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_1 :
    pcp131_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_2 :
    pcp131_odBoxOk 32
      ⟨34, 35, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_3 :
    pcp131_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_4 :
    pcp131_odBoxOk 32
      ⟨36, 38, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_5 :
    pcp131_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_6 :
    pcp131_odBoxOk 32
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_7 :
    pcp131_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_8 :
    pcp131_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od32_s0_9 :
    pcp131_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 0, true⟩, ⟨67, 68, 2, 15, 7, 0, false⟩, ⟨34, 35, 1, 14, 8, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 38, 1, 12, 7, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp131_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 32 48 1 48 1 66 2 pcp131_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od32_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od32_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 32
        66 2 48 1) :=
  pcp131_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp131_od32_s0_boxes rfl pcp131_od32_s0_ok

theorem pcp131_od33_s0_0 :
    pcp131_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_1 :
    pcp131_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_2 :
    pcp131_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_3 :
    pcp131_odBoxOk 33
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_4 :
    pcp131_odBoxOk 33
      ⟨143, 147, 4, 13, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_5 :
    pcp131_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_6 :
    pcp131_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_7 :
    pcp131_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_8 :
    pcp131_odBoxOk 33
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_9 :
    pcp131_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_10 :
    pcp131_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_11 :
    pcp131_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_12 :
    pcp131_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_13 :
    pcp131_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_14 :
    pcp131_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od33_s0_15 :
    pcp131_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨138, 139, 4, 14, 5, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 143, 4, 13, 5, 0, false⟩, ⟨143, 147, 4, 13, 9, 0, false⟩, ⟨147, 151, 4, 12, 7, 0, false⟩,
   ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 7, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp131_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 33 48 1 192 4 68 2 pcp131_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od33_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 33
        68 2 192 4) :=
  pcp131_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp131_od33_s0_boxes rfl pcp131_od33_s0_ok

theorem pcp131_od34_s0_0 :
    pcp131_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_1 :
    pcp131_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_2 :
    pcp131_odBoxOk 34
      ⟨36, 37, 1, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_3 :
    pcp131_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_4 :
    pcp131_odBoxOk 34
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_5 :
    pcp131_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_6 :
    pcp131_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_7 :
    pcp131_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od34_s0_8 :
    pcp131_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 0, true⟩, ⟨71, 72, 2, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 7, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp131_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 34 48 1 48 1 70 2 pcp131_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od34_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 34
        70 2 48 1) :=
  pcp131_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp131_od34_s0_boxes rfl pcp131_od34_s0_ok

theorem pcp131_od35_s0_0 :
    pcp131_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_1 :
    pcp131_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_2 :
    pcp131_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_3 :
    pcp131_odBoxOk 35
      ⟨149, 153, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_4 :
    pcp131_odBoxOk 35
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_5 :
    pcp131_odBoxOk 35
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_6 :
    pcp131_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_7 :
    pcp131_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_8 :
    pcp131_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_9 :
    pcp131_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_10 :
    pcp131_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_11 :
    pcp131_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_12 :
    pcp131_odBoxOk 35
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od35_s0_13 :
    pcp131_odBoxOk 35
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨146, 147, 4, 12, 5, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 8, 1, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩,
   ⟨161, 165, 4, 8, 7, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp131_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 35 48 1 384 8 72 2 pcp131_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od35_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 35
        72 2 384 8) :=
  pcp131_oddSeg 35 72 2 (by decide) 384 8 (by decide)
    pcp131_od35_s0_boxes rfl pcp131_od35_s0_ok

theorem pcp131_od36_s0_0 :
    pcp131_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_1 :
    pcp131_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_2 :
    pcp131_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_3 :
    pcp131_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_4 :
    pcp131_odBoxOk 36
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_5 :
    pcp131_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_6 :
    pcp131_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od36_s0_7 :
    pcp131_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp131_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp131_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 36 48 1 48 1 74 2 pcp131_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od36_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 36
        74 2 48 1) :=
  pcp131_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp131_od36_s0_boxes rfl pcp131_od36_s0_ok

theorem pcp131_od37_s0_0 :
    pcp131_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_1 :
    pcp131_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_2 :
    pcp131_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_3 :
    pcp131_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_4 :
    pcp131_odBoxOk 37
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_5 :
    pcp131_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_6 :
    pcp131_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_7 :
    pcp131_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_8 :
    pcp131_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_9 :
    pcp131_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_10 :
    pcp131_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od37_s0_11 :
    pcp131_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨154, 155, 4, 10, 5, 0, false⟩, ⟨155, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 8, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp131_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 37 48 1 384 8 76 2 pcp131_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od37_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 37
        76 2 384 8) :=
  pcp131_oddSeg 37 76 2 (by decide) 384 8 (by decide)
    pcp131_od37_s0_boxes rfl pcp131_od37_s0_ok

theorem pcp131_od38_s0_0 :
    pcp131_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od38_s0_1 :
    pcp131_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od38_s0_2 :
    pcp131_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od38_s0_3 :
    pcp131_odBoxOk 38
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od38_s0_4 :
    pcp131_odBoxOk 38
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od38_s0_5 :
    pcp131_odBoxOk 38
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 6, 0, true⟩, ⟨79, 80, 2, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 7, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp131_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 38 48 1 48 1 78 2 pcp131_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od38_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od38_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 38
        78 2 48 1) :=
  pcp131_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp131_od38_s0_boxes rfl pcp131_od38_s0_ok

theorem pcp131_od39_s0_0 :
    pcp131_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_1 :
    pcp131_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_2 :
    pcp131_odBoxOk 39
      ⟨82, 83, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_3 :
    pcp131_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_4 :
    pcp131_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_5 :
    pcp131_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_6 :
    pcp131_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_7 :
    pcp131_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_8 :
    pcp131_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od39_s0_9 :
    pcp131_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 8, 1, false⟩, ⟨82, 83, 2, 7, 5, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp131_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 39 48 1 192 4 80 2 pcp131_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od39_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 39
        80 2 192 4) :=
  pcp131_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp131_od39_s0_boxes rfl pcp131_od39_s0_ok

theorem pcp131_od40_s0_0 :
    pcp131_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od40_s0_1 :
    pcp131_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od40_s0_2 :
    pcp131_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od40_s0_3 :
    pcp131_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od40_s0_4 :
    pcp131_odBoxOk 40
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp131_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 6, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp131_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 40 48 1 48 1 82 2 pcp131_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od40_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od40_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 40
        82 2 48 1) :=
  pcp131_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp131_od40_s0_boxes rfl pcp131_od40_s0_ok

theorem pcp131_od41_s0_0 :
    pcp131_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_1 :
    pcp131_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_2 :
    pcp131_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_3 :
    pcp131_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_4 :
    pcp131_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_5 :
    pcp131_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_6 :
    pcp131_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od41_s0_7 :
    pcp131_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 5, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp131_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 41 48 1 192 4 84 2 pcp131_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od41_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 41
        84 2 192 4) :=
  pcp131_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp131_od41_s0_boxes rfl pcp131_od41_s0_ok

theorem pcp131_od42_s0_0 :
    pcp131_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od42_s0_1 :
    pcp131_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od42_s0_2 :
    pcp131_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od42_s0_3 :
    pcp131_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od42_s0_4 :
    pcp131_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp131_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 42 48 1 48 1 86 2 pcp131_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od42_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 42
        86 2 48 1) :=
  pcp131_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp131_od42_s0_boxes rfl pcp131_od42_s0_ok

theorem pcp131_od43_s0_0 :
    pcp131_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od43_s0_1 :
    pcp131_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od43_s0_2 :
    pcp131_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp131_od43_s0_3 :
    pcp131_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od43_s0_4 :
    pcp131_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp131_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 43 48 1 48 1 88 2 pcp131_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od43_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 43
        88 2 48 1) :=
  pcp131_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp131_od43_s0_boxes rfl pcp131_od43_s0_ok

theorem pcp131_od44_s0_0 :
    pcp131_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od44_s0_1 :
    pcp131_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od44_s0_2 :
    pcp131_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od44_s0_3 :
    pcp131_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp131_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 44 48 1 48 1 90 2 pcp131_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od44_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 44
        90 2 48 1) :=
  pcp131_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp131_od44_s0_boxes rfl pcp131_od44_s0_ok

theorem pcp131_od45_s0_0 :
    pcp131_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od45_s0_1 :
    pcp131_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp131_od45_s0_2 :
    pcp131_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp131_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 45 48 1 48 1 92 2 pcp131_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od45_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 45
        92 2 48 1) :=
  pcp131_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp131_od45_s0_boxes rfl pcp131_od45_s0_ok

theorem pcp131_od46_s0_0 :
    pcp131_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp131_od46_s0_1 :
    pcp131_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp131_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp131_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp131_pPos pcp131_pNeg pcp131_pPosCol pcp131_pNegCol
      4096 4102 10920 10935 8000 46 48 1 96 2 94 2 pcp131_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp131_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp131_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp131_od46_s0 :
    OnRect 4096 4102 10920 10935 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp131_alpha 48 1 46
        94 2 96 2) :=
  pcp131_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp131_od46_s0_boxes rfl pcp131_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
