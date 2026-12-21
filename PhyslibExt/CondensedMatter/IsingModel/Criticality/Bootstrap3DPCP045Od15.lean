/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od33_s0_0 :
    pcp045_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_1 :
    pcp045_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_2 :
    pcp045_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_3 :
    pcp045_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_4 :
    pcp045_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_5 :
    pcp045_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_6 :
    pcp045_odBoxOk 33
      ⟨151, 155, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_7 :
    pcp045_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_8 :
    pcp045_odBoxOk 33
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_9 :
    pcp045_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_10 :
    pcp045_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_11 :
    pcp045_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_12 :
    pcp045_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_13 :
    pcp045_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_14 :
    pcp045_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od33_s0_15 :
    pcp045_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 7, 0, true⟩, ⟨138, 139, 4, 14, 5, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 7, 0, false⟩, ⟨143, 147, 4, 13, 8, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 6, 1, false⟩, ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 7, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 33 48 1 192 4 68 2 pcp045_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od33_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 33
        68 2 192 4) :=
  pcp045_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp045_od33_s0_boxes rfl pcp045_od33_s0_ok

theorem pcp045_od34_s0_0 :
    pcp045_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_1 :
    pcp045_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_2 :
    pcp045_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_3 :
    pcp045_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_4 :
    pcp045_odBoxOk 34
      ⟨38, 40, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_5 :
    pcp045_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_6 :
    pcp045_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_7 :
    pcp045_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od34_s0_8 :
    pcp045_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 3, true⟩, ⟨71, 72, 2, 13, 7, 1, false⟩, ⟨36, 37, 1, 12, 8, 1, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 9, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp045_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 34 48 1 48 1 70 2 pcp045_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od34_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 34
        70 2 48 1) :=
  pcp045_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp045_od34_s0_boxes rfl pcp045_od34_s0_ok

theorem pcp045_od35_s0_0 :
    pcp045_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_1 :
    pcp045_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_2 :
    pcp045_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_3 :
    pcp045_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_4 :
    pcp045_odBoxOk 35
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_5 :
    pcp045_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_6 :
    pcp045_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_7 :
    pcp045_odBoxOk 35
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_8 :
    pcp045_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_9 :
    pcp045_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_10 :
    pcp045_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_11 :
    pcp045_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_12 :
    pcp045_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od35_s0_13 :
    pcp045_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 7, 0, true⟩, ⟨146, 147, 4, 12, 5, 1, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩,
   ⟨149, 151, 4, 11, 7, 0, false⟩, ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 7, 0, false⟩, ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 35 48 1 192 4 72 2 pcp045_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od35_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 35
        72 2 192 4) :=
  pcp045_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp045_od35_s0_boxes rfl pcp045_od35_s0_ok

theorem pcp045_od36_s0_0 :
    pcp045_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_1 :
    pcp045_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_2 :
    pcp045_odBoxOk 36
      ⟨38, 39, 1, 10, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_3 :
    pcp045_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_4 :
    pcp045_odBoxOk 36
      ⟨40, 42, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_5 :
    pcp045_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_6 :
    pcp045_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od36_s0_7 :
    pcp045_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 8, 0, true⟩, ⟨75, 76, 2, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 10, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 42, 1, 8, 8, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp045_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 36 48 1 48 1 74 2 pcp045_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od36_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 36
        74 2 48 1) :=
  pcp045_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp045_od36_s0_boxes rfl pcp045_od36_s0_ok

theorem pcp045_od37_s0_0 :
    pcp045_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_1 :
    pcp045_odBoxOk 37
      ⟨154, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_2 :
    pcp045_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_3 :
    pcp045_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_4 :
    pcp045_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_5 :
    pcp045_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_6 :
    pcp045_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_7 :
    pcp045_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_8 :
    pcp045_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_9 :
    pcp045_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_10 :
    pcp045_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od37_s0_11 :
    pcp045_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨154, 155, 4, 10, 7, 0, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩,
   ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 8, 0, false⟩,
   ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 37 48 1 192 4 76 2 pcp045_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od37_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 37
        76 2 192 4) :=
  pcp045_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp045_od37_s0_boxes rfl pcp045_od37_s0_ok

theorem pcp045_od38_s0_0 :
    pcp045_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od38_s0_1 :
    pcp045_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od38_s0_2 :
    pcp045_odBoxOk 38
      ⟨40, 41, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od38_s0_3 :
    pcp045_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od38_s0_4 :
    pcp045_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od38_s0_5 :
    pcp045_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od38_s0_6 :
    pcp045_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 8, 0, true⟩, ⟨79, 80, 2, 9, 6, 1, false⟩, ⟨40, 41, 1, 8, 8, 0, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp045_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 38 48 1 48 1 78 2 pcp045_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od38_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 38
        78 2 48 1) :=
  pcp045_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp045_od38_s0_boxes rfl pcp045_od38_s0_ok

theorem pcp045_od39_s0_0 :
    pcp045_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_1 :
    pcp045_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_2 :
    pcp045_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_3 :
    pcp045_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_4 :
    pcp045_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_5 :
    pcp045_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_6 :
    pcp045_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_7 :
    pcp045_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_8 :
    pcp045_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od39_s0_9 :
    pcp045_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 6, 0, false⟩, ⟨163, 165, 4, 8, 6, 1, false⟩,
   ⟨165, 169, 4, 7, 7, 1, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp045_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 39 48 1 384 8 80 2 pcp045_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od39_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 39
        80 2 384 8) :=
  pcp045_oddSeg 39 80 2 (by decide) 384 8 (by decide)
    pcp045_od39_s0_boxes rfl pcp045_od39_s0_ok

theorem pcp045_od40_s0_0 :
    pcp045_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od40_s0_1 :
    pcp045_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od40_s0_2 :
    pcp045_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od40_s0_3 :
    pcp045_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od40_s0_4 :
    pcp045_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od40_s0_5 :
    pcp045_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp045_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 40 48 1 48 1 82 2 pcp045_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od40_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 40
        82 2 48 1) :=
  pcp045_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp045_od40_s0_boxes rfl pcp045_od40_s0_ok

theorem pcp045_od41_s0_0 :
    pcp045_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_1 :
    pcp045_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_2 :
    pcp045_odBoxOk 41
      ⟨171, 173, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_3 :
    pcp045_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_4 :
    pcp045_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_5 :
    pcp045_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_6 :
    pcp045_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od41_s0_7 :
    pcp045_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨170, 171, 4, 6, 5, 0, false⟩, ⟨171, 173, 4, 6, 5, 1, false⟩,
   ⟨173, 177, 4, 5, 5, 1, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp045_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 41 48 1 384 8 84 2 pcp045_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od41_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 41
        84 2 384 8) :=
  pcp045_oddSeg 41 84 2 (by decide) 384 8 (by decide)
    pcp045_od41_s0_boxes rfl pcp045_od41_s0_ok

theorem pcp045_od42_s0_0 :
    pcp045_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od42_s0_1 :
    pcp045_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od42_s0_2 :
    pcp045_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od42_s0_3 :
    pcp045_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od42_s0_4 :
    pcp045_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp045_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 42 48 1 48 1 86 2 pcp045_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od42_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 42
        86 2 48 1) :=
  pcp045_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp045_od42_s0_boxes rfl pcp045_od42_s0_ok

theorem pcp045_od43_s0_0 :
    pcp045_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od43_s0_1 :
    pcp045_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od43_s0_2 :
    pcp045_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od43_s0_3 :
    pcp045_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od43_s0_4 :
    pcp045_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od43_s0_5 :
    pcp045_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 0, false⟩, ⟨179, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 1, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp045_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 43 48 1 384 8 88 2 pcp045_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od43_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 43
        88 2 384 8) :=
  pcp045_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp045_od43_s0_boxes rfl pcp045_od43_s0_ok

theorem pcp045_od44_s0_0 :
    pcp045_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od44_s0_1 :
    pcp045_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od44_s0_2 :
    pcp045_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od44_s0_3 :
    pcp045_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp045_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 44 48 1 48 1 90 2 pcp045_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od44_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 44
        90 2 48 1) :=
  pcp045_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp045_od44_s0_boxes rfl pcp045_od44_s0_ok

theorem pcp045_od45_s0_0 :
    pcp045_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od45_s0_1 :
    pcp045_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od45_s0_2 :
    pcp045_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od45_s0_3 :
    pcp045_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨186, 187, 4, 2, 2, 0, false⟩, ⟨187, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp045_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 45 48 1 192 4 92 2 pcp045_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od45_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 45
        92 2 192 4) :=
  pcp045_oddSeg 45 92 2 (by decide) 192 4 (by decide)
    pcp045_od45_s0_boxes rfl pcp045_od45_s0_ok

theorem pcp045_od46_s0_0 :
    pcp045_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od46_s0_1 :
    pcp045_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp045_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 46 48 1 96 2 94 2 pcp045_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od46_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 46
        94 2 96 2) :=
  pcp045_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp045_od46_s0_boxes rfl pcp045_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
