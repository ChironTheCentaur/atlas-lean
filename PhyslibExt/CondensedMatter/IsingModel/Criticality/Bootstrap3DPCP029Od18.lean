/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 18 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od33_s0_0 :
    pcp029_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_1 :
    pcp029_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_2 :
    pcp029_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_3 :
    pcp029_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_4 :
    pcp029_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_5 :
    pcp029_odBoxOk 33
      ⟨145, 149, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_6 :
    pcp029_odBoxOk 33
      ⟨149, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_7 :
    pcp029_odBoxOk 33
      ⟨153, 157, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_8 :
    pcp029_odBoxOk 33
      ⟨157, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_9 :
    pcp029_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_10 :
    pcp029_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_11 :
    pcp029_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_12 :
    pcp029_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_13 :
    pcp029_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_14 :
    pcp029_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_15 :
    pcp029_odBoxOk 33
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od33_s0_16 :
    pcp029_odBoxOk 33
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp029_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 1, true⟩, ⟨138, 139, 4, 14, 5, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 6, 1, false⟩, ⟨143, 145, 4, 13, 6, 1, false⟩, ⟨145, 149, 4, 12, 8, 1, false⟩,
   ⟨149, 153, 4, 11, 7, 1, false⟩, ⟨153, 157, 4, 10, 7, 1, false⟩, ⟨157, 161, 4, 9, 7, 1, false⟩,
   ⟨161, 165, 4, 8, 6, 1, false⟩, ⟨165, 169, 4, 7, 6, 1, false⟩, ⟨169, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp029_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 33 48 1 384 8 68 2 pcp029_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od33_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od33_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 33
        68 2 384 8) :=
  pcp029_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp029_od33_s0_boxes rfl pcp029_od33_s0_ok

theorem pcp029_od34_s0_0 :
    pcp029_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_1 :
    pcp029_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_2 :
    pcp029_odBoxOk 34
      ⟨72, 73, 2, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_3 :
    pcp029_odBoxOk 34
      ⟨73, 75, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_4 :
    pcp029_odBoxOk 34
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_5 :
    pcp029_odBoxOk 34
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_6 :
    pcp029_odBoxOk 34
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_7 :
    pcp029_odBoxOk 34
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_8 :
    pcp029_odBoxOk 34
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_9 :
    pcp029_odBoxOk 34
      ⟨85, 89, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_10 :
    pcp029_odBoxOk 34
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od34_s0_11 :
    pcp029_odBoxOk 34
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 4, true⟩, ⟨71, 72, 2, 13, 7, 1, false⟩, ⟨72, 73, 2, 12, 8, 0, false⟩,
   ⟨73, 75, 2, 12, 7, 1, false⟩, ⟨75, 77, 2, 11, 7, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 6, 1, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 34 48 1 192 4 70 2 pcp029_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od34_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od34_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 34
        70 2 192 4) :=
  pcp029_oddSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp029_od34_s0_boxes rfl pcp029_od34_s0_ok

theorem pcp029_od35_s0_0 :
    pcp029_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_1 :
    pcp029_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_2 :
    pcp029_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_3 :
    pcp029_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_4 :
    pcp029_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_5 :
    pcp029_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_6 :
    pcp029_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_7 :
    pcp029_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_8 :
    pcp029_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_9 :
    pcp029_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_10 :
    pcp029_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_11 :
    pcp029_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_12 :
    pcp029_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od35_s0_13 :
    pcp029_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp029_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 0, true⟩, ⟨146, 147, 4, 12, 5, 1, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩,
   ⟨149, 151, 4, 11, 6, 1, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩,
   ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp029_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 35 48 1 192 4 72 2 pcp029_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od35_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 35
        72 2 192 4) :=
  pcp029_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp029_od35_s0_boxes rfl pcp029_od35_s0_ok

theorem pcp029_od36_s0_0 :
    pcp029_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_1 :
    pcp029_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_2 :
    pcp029_odBoxOk 36
      ⟨38, 39, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_3 :
    pcp029_odBoxOk 36
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_4 :
    pcp029_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_5 :
    pcp029_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_6 :
    pcp029_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_7 :
    pcp029_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_8 :
    pcp029_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od36_s0_9 :
    pcp029_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨75, 76, 2, 11, 7, 1, false⟩, ⟨38, 39, 1, 10, 9, 1, false⟩,
   ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp029_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 36 48 1 96 2 74 2 pcp029_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od36_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od36_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 36
        74 2 96 2) :=
  pcp029_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp029_od36_s0_boxes rfl pcp029_od36_s0_ok

theorem pcp029_od37_s0_0 :
    pcp029_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_1 :
    pcp029_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_2 :
    pcp029_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_3 :
    pcp029_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_4 :
    pcp029_odBoxOk 37
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_5 :
    pcp029_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_6 :
    pcp029_odBoxOk 37
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_7 :
    pcp029_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_8 :
    pcp029_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_9 :
    pcp029_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_10 :
    pcp029_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od37_s0_11 :
    pcp029_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp029_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 7, 0, true⟩, ⟨154, 155, 4, 10, 5, 1, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩,
   ⟨157, 159, 4, 9, 6, 1, false⟩, ⟨159, 163, 4, 9, 8, 1, false⟩, ⟨163, 167, 4, 8, 7, 1, false⟩,
   ⟨167, 171, 4, 7, 6, 1, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩,
   ⟨179, 183, 4, 4, 4, 1, false⟩, ⟨183, 187, 4, 3, 3, 1, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp029_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 37 48 1 192 4 76 2 pcp029_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od37_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 37
        76 2 192 4) :=
  pcp029_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp029_od37_s0_boxes rfl pcp029_od37_s0_ok

theorem pcp029_od38_s0_0 :
    pcp029_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_1 :
    pcp029_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_2 :
    pcp029_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_3 :
    pcp029_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_4 :
    pcp029_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_5 :
    pcp029_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_6 :
    pcp029_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_7 :
    pcp029_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od38_s0_8 :
    pcp029_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp029_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 4, true⟩, ⟨79, 80, 2, 9, 7, 1, false⟩, ⟨40, 41, 1, 8, 7, 1, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp029_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 38 48 1 48 1 78 2 pcp029_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od38_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od38_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 38
        78 2 48 1) :=
  pcp029_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp029_od38_s0_boxes rfl pcp029_od38_s0_ok

theorem pcp029_od39_s0_0 :
    pcp029_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_1 :
    pcp029_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_2 :
    pcp029_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_3 :
    pcp029_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_4 :
    pcp029_odBoxOk 39
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_5 :
    pcp029_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_6 :
    pcp029_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_7 :
    pcp029_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_8 :
    pcp029_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od39_s0_9 :
    pcp029_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp029_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 5, 1, false⟩, ⟨163, 165, 4, 8, 6, 1, false⟩,
   ⟨165, 167, 4, 7, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩,
   ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩, ⟨183, 187, 4, 3, 3, 1, false⟩,
   ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp029_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 39 48 1 192 4 80 2 pcp029_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od39_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 39
        80 2 192 4) :=
  pcp029_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp029_od39_s0_boxes rfl pcp029_od39_s0_ok

theorem pcp029_od40_s0_0 :
    pcp029_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od40_s0_1 :
    pcp029_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od40_s0_2 :
    pcp029_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od40_s0_3 :
    pcp029_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od40_s0_4 :
    pcp029_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od40_s0_5 :
    pcp029_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od40_s0_6 :
    pcp029_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp029_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 4, true⟩, ⟨83, 84, 2, 7, 6, 1, false⟩, ⟨42, 43, 1, 6, 6, 1, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp029_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 40 48 1 48 1 82 2 pcp029_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od40_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 40
        82 2 48 1) :=
  pcp029_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp029_od40_s0_boxes rfl pcp029_od40_s0_ok

theorem pcp029_od41_s0_0 :
    pcp029_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_1 :
    pcp029_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_2 :
    pcp029_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_3 :
    pcp029_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_4 :
    pcp029_odBoxOk 41
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_5 :
    pcp029_odBoxOk 41
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_6 :
    pcp029_odBoxOk 41
      ⟨183, 187, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od41_s0_7 :
    pcp029_odBoxOk 41
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp029_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨170, 171, 4, 6, 5, 1, false⟩, ⟨171, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 175, 4, 5, 5, 1, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩,
   ⟨183, 187, 4, 3, 3, 1, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp029_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 41 48 1 192 4 84 2 pcp029_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od41_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 41
        84 2 192 4) :=
  pcp029_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp029_od41_s0_boxes rfl pcp029_od41_s0_ok

theorem pcp029_od42_s0_0 :
    pcp029_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od42_s0_1 :
    pcp029_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od42_s0_2 :
    pcp029_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od42_s0_3 :
    pcp029_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od42_s0_4 :
    pcp029_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od42_s0_5 :
    pcp029_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp029_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp029_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 42 48 1 48 1 86 2 pcp029_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od42_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 42
        86 2 48 1) :=
  pcp029_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp029_od42_s0_boxes rfl pcp029_od42_s0_ok

theorem pcp029_od43_s0_0 :
    pcp029_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp029_od43_s0_1 :
    pcp029_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od43_s0_2 :
    pcp029_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od43_s0_3 :
    pcp029_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od43_s0_4 :
    pcp029_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od43_s0_5 :
    pcp029_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp029_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 1, false⟩, ⟨179, 181, 4, 4, 4, 1, false⟩,
   ⟨181, 185, 4, 3, 3, 1, false⟩, ⟨370, 377, 8, 2, 2, 1, false⟩, ⟨377, 384, 8, 1, 1, 1, false⟩]
theorem pcp029_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 43 48 1 384 8 88 2 pcp029_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od43_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 43
        88 2 384 8) :=
  pcp029_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp029_od43_s0_boxes rfl pcp029_od43_s0_ok

theorem pcp029_od44_s0_0 :
    pcp029_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
theorem pcp029_od44_s0_1 :
    pcp029_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od44_s0_2 :
    pcp029_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od44_s0_3 :
    pcp029_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp029_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 3, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp029_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 44 48 1 48 1 90 2 pcp029_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od44_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 44
        90 2 48 1) :=
  pcp029_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp029_od44_s0_boxes rfl pcp029_od44_s0_ok

theorem pcp029_od45_s0_0 :
    pcp029_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp029_od45_s0_1 :
    pcp029_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od45_s0_2 :
    pcp029_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od45_s0_3 :
    pcp029_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp029_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨186, 187, 4, 2, 2, 1, false⟩, ⟨187, 189, 4, 2, 2, 1, false⟩,
   ⟨189, 192, 4, 1, 1, 1, false⟩]
theorem pcp029_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 45 48 1 192 4 92 2 pcp029_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od45_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 45
        92 2 192 4) :=
  pcp029_oddSeg 45 92 2 (by decide) 192 4 (by decide)
    pcp029_od45_s0_boxes rfl pcp029_od45_s0_ok

theorem pcp029_od46_s0_0 :
    pcp029_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od46_s0_1 :
    pcp029_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp029_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 1, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp029_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 46 48 1 96 2 94 2 pcp029_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od46_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 46
        94 2 96 2) :=
  pcp029_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp029_od46_s0_boxes rfl pcp029_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
