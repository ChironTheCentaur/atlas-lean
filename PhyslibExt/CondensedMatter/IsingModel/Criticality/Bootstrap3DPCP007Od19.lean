/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Odd Continuum Chunk 19 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_od33_s0_0 :
    pcp007_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_1 :
    pcp007_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_2 :
    pcp007_odBoxOk 33
      ⟨139, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_3 :
    pcp007_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_4 :
    pcp007_odBoxOk 33
      ⟨143, 145, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_5 :
    pcp007_odBoxOk 33
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_6 :
    pcp007_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_7 :
    pcp007_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_8 :
    pcp007_odBoxOk 33
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_9 :
    pcp007_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_10 :
    pcp007_odBoxOk 33
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_11 :
    pcp007_odBoxOk 33
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_12 :
    pcp007_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_13 :
    pcp007_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_14 :
    pcp007_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_15 :
    pcp007_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_16 :
    pcp007_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od33_s0_17 :
    pcp007_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 4, true⟩, ⟨138, 139, 4, 14, 6, 1, false⟩, ⟨139, 141, 4, 14, 8, 1, false⟩,
   ⟨141, 143, 4, 13, 7, 1, false⟩, ⟨143, 145, 4, 13, 8, 0, false⟩, ⟨145, 147, 4, 12, 7, 0, false⟩,
   ⟨147, 149, 4, 12, 6, 0, false⟩, ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩,
   ⟨155, 159, 4, 10, 7, 1, false⟩, ⟨159, 163, 4, 9, 7, 0, false⟩, ⟨163, 167, 4, 8, 7, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 33 48 1 192 4 68 2 pcp007_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od33_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od33_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 33
        68 2 192 4) :=
  pcp007_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp007_od33_s0_boxes rfl pcp007_od33_s0_ok

theorem pcp007_od34_s0_0 :
    pcp007_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_1 :
    pcp007_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_2 :
    pcp007_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_3 :
    pcp007_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_4 :
    pcp007_odBoxOk 34
      ⟨147, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_5 :
    pcp007_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_6 :
    pcp007_odBoxOk 34
      ⟨151, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_7 :
    pcp007_odBoxOk 34
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_8 :
    pcp007_odBoxOk 34
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_9 :
    pcp007_odBoxOk 34
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_10 :
    pcp007_odBoxOk 34
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_11 :
    pcp007_odBoxOk 34
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_12 :
    pcp007_odBoxOk 34
      ⟨163, 167, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_13 :
    pcp007_odBoxOk 34
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_14 :
    pcp007_odBoxOk 34
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_15 :
    pcp007_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_16 :
    pcp007_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_17 :
    pcp007_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od34_s0_18 :
    pcp007_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 4, true⟩, ⟨142, 143, 4, 13, 6, 1, false⟩, ⟨143, 145, 4, 13, 7, 1, false⟩,
   ⟨145, 147, 4, 12, 7, 1, false⟩, ⟨147, 149, 4, 12, 7, 1, false⟩, ⟨149, 151, 4, 11, 6, 1, false⟩,
   ⟨151, 153, 4, 11, 7, 0, false⟩, ⟨153, 155, 4, 10, 7, 0, false⟩, ⟨155, 157, 4, 10, 7, 0, false⟩,
   ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 161, 4, 9, 6, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 7, 1, false⟩, ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 34 48 1 192 4 70 2 pcp007_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od34_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od34_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 34
        70 2 192 4) :=
  pcp007_oddSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp007_od34_s0_boxes rfl pcp007_od34_s0_ok

theorem pcp007_od35_s0_0 :
    pcp007_odBoxOk 35
      ⟨72, 73, 2, 12, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_1 :
    pcp007_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_2 :
    pcp007_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_3 :
    pcp007_odBoxOk 35
      ⟨149, 151, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_4 :
    pcp007_odBoxOk 35
      ⟨151, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_5 :
    pcp007_odBoxOk 35
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_6 :
    pcp007_odBoxOk 35
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_7 :
    pcp007_odBoxOk 35
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_8 :
    pcp007_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_9 :
    pcp007_odBoxOk 35
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_10 :
    pcp007_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_11 :
    pcp007_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_12 :
    pcp007_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_13 :
    pcp007_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_14 :
    pcp007_odBoxOk 35
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od35_s0_15 :
    pcp007_odBoxOk 35
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 11, 1, true⟩, ⟨146, 147, 4, 12, 6, 1, false⟩, ⟨147, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 151, 4, 11, 8, 0, false⟩, ⟨151, 153, 4, 11, 7, 0, false⟩, ⟨153, 155, 4, 10, 7, 0, false⟩,
   ⟨155, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 8, 1, false⟩, ⟨161, 165, 4, 8, 7, 1, false⟩,
   ⟨165, 169, 4, 7, 7, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp007_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 35 48 1 384 8 72 2 pcp007_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od35_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od35_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 35
        72 2 384 8) :=
  pcp007_oddSeg 35 72 2 (by decide) 384 8 (by decide)
    pcp007_od35_s0_boxes rfl pcp007_od35_s0_ok

theorem pcp007_od36_s0_0 :
    pcp007_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_1 :
    pcp007_odBoxOk 36
      ⟨150, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_2 :
    pcp007_odBoxOk 36
      ⟨151, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_3 :
    pcp007_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_4 :
    pcp007_odBoxOk 36
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_5 :
    pcp007_odBoxOk 36
      ⟨157, 159, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_6 :
    pcp007_odBoxOk 36
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_7 :
    pcp007_odBoxOk 36
      ⟨161, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_8 :
    pcp007_odBoxOk 36
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_9 :
    pcp007_odBoxOk 36
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_10 :
    pcp007_odBoxOk 36
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_11 :
    pcp007_odBoxOk 36
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_12 :
    pcp007_odBoxOk 36
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_13 :
    pcp007_odBoxOk 36
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_14 :
    pcp007_odBoxOk 36
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_15 :
    pcp007_odBoxOk 36
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od36_s0_16 :
    pcp007_odBoxOk 36
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨150, 151, 4, 11, 6, 1, false⟩, ⟨151, 153, 4, 11, 7, 1, false⟩,
   ⟨153, 155, 4, 10, 7, 1, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩, ⟨157, 159, 4, 9, 8, 0, false⟩,
   ⟨159, 161, 4, 9, 7, 0, false⟩, ⟨161, 163, 4, 8, 7, 0, false⟩, ⟨163, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp007_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 36 48 1 384 8 74 2 pcp007_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od36_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od36_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 36
        74 2 384 8) :=
  pcp007_oddSeg 36 74 2 (by decide) 384 8 (by decide)
    pcp007_od36_s0_boxes rfl pcp007_od36_s0_ok

theorem pcp007_od37_s0_0 :
    pcp007_odBoxOk 37
      ⟨76, 77, 2, 10, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_1 :
    pcp007_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_2 :
    pcp007_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_3 :
    pcp007_odBoxOk 37
      ⟨157, 159, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_4 :
    pcp007_odBoxOk 37
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_5 :
    pcp007_odBoxOk 37
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_6 :
    pcp007_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_7 :
    pcp007_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_8 :
    pcp007_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_9 :
    pcp007_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_10 :
    pcp007_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_11 :
    pcp007_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od37_s0_12 :
    pcp007_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 9, 1, true⟩, ⟨154, 155, 4, 10, 6, 1, false⟩, ⟨155, 157, 4, 10, 7, 1, false⟩,
   ⟨157, 159, 4, 9, 8, 0, false⟩, ⟨159, 161, 4, 9, 7, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 8, 1, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 37 48 1 192 4 76 2 pcp007_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od37_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od37_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 37
        76 2 192 4) :=
  pcp007_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp007_od37_s0_boxes rfl pcp007_od37_s0_ok

theorem pcp007_od38_s0_0 :
    pcp007_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_1 :
    pcp007_odBoxOk 38
      ⟨158, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_2 :
    pcp007_odBoxOk 38
      ⟨159, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_3 :
    pcp007_odBoxOk 38
      ⟨161, 163, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_4 :
    pcp007_odBoxOk 38
      ⟨163, 165, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_5 :
    pcp007_odBoxOk 38
      ⟨165, 167, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_6 :
    pcp007_odBoxOk 38
      ⟨167, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_7 :
    pcp007_odBoxOk 38
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_8 :
    pcp007_odBoxOk 38
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_9 :
    pcp007_odBoxOk 38
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_10 :
    pcp007_odBoxOk 38
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_11 :
    pcp007_odBoxOk 38
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_12 :
    pcp007_odBoxOk 38
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od38_s0_13 :
    pcp007_odBoxOk 38
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp007_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 4, true⟩, ⟨158, 159, 4, 9, 6, 1, false⟩, ⟨159, 161, 4, 9, 7, 1, false⟩,
   ⟨161, 163, 4, 8, 7, 1, false⟩, ⟨163, 165, 4, 8, 8, 0, false⟩, ⟨165, 167, 4, 7, 7, 0, false⟩,
   ⟨167, 169, 4, 7, 7, 0, false⟩, ⟨169, 171, 4, 6, 6, 0, false⟩, ⟨171, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 175, 4, 5, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp007_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 38 48 1 192 4 78 2 pcp007_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od38_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od38_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 38
        78 2 192 4) :=
  pcp007_oddSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp007_od38_s0_boxes rfl pcp007_od38_s0_ok

theorem pcp007_od39_s0_0 :
    pcp007_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_1 :
    pcp007_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_2 :
    pcp007_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_3 :
    pcp007_odBoxOk 39
      ⟨165, 167, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_4 :
    pcp007_odBoxOk 39
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_5 :
    pcp007_odBoxOk 39
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_6 :
    pcp007_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_7 :
    pcp007_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_8 :
    pcp007_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_9 :
    pcp007_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od39_s0_10 :
    pcp007_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 1, true⟩, ⟨162, 163, 4, 8, 6, 1, false⟩, ⟨163, 165, 4, 8, 7, 1, false⟩,
   ⟨165, 167, 4, 7, 7, 0, false⟩, ⟨167, 169, 4, 7, 6, 0, false⟩, ⟨169, 171, 4, 6, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 39 48 1 192 4 80 2 pcp007_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od39_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od39_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 39
        80 2 192 4) :=
  pcp007_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp007_od39_s0_boxes rfl pcp007_od39_s0_ok

theorem pcp007_od40_s0_0 :
    pcp007_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_1 :
    pcp007_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_2 :
    pcp007_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_3 :
    pcp007_odBoxOk 40
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_4 :
    pcp007_odBoxOk 40
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_5 :
    pcp007_odBoxOk 40
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_6 :
    pcp007_odBoxOk 40
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_7 :
    pcp007_odBoxOk 40
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_8 :
    pcp007_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_9 :
    pcp007_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od40_s0_10 :
    pcp007_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 1, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨84, 85, 2, 6, 6, 1, false⟩,
   ⟨85, 86, 2, 6, 6, 0, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩, ⟨87, 88, 2, 5, 5, 0, false⟩,
   ⟨88, 89, 2, 4, 4, 0, false⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp007_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 40 48 1 48 1 82 2 pcp007_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od40_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od40_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 40
        82 2 48 1) :=
  pcp007_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp007_od40_s0_boxes rfl pcp007_od40_s0_ok

theorem pcp007_od41_s0_0 :
    pcp007_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_1 :
    pcp007_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_2 :
    pcp007_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_3 :
    pcp007_odBoxOk 41
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_4 :
    pcp007_odBoxOk 41
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_5 :
    pcp007_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_6 :
    pcp007_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_7 :
    pcp007_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od41_s0_8 :
    pcp007_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 1, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨88, 89, 2, 4, 4, 0, false⟩, ⟨89, 91, 2, 4, 4, 1, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp007_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 41 48 1 192 4 84 2 pcp007_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od41_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od41_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 41
        84 2 192 4) :=
  pcp007_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp007_od41_s0_boxes rfl pcp007_od41_s0_ok

theorem pcp007_od42_s0_0 :
    pcp007_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_1 :
    pcp007_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_2 :
    pcp007_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_3 :
    pcp007_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_4 :
    pcp007_odBoxOk 42
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_5 :
    pcp007_odBoxOk 42
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_6 :
    pcp007_odBoxOk 42
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_7 :
    pcp007_odBoxOk 42
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od42_s0_8 :
    pcp007_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp007_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 1, false⟩,
   ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩, ⟨91, 92, 2, 3, 3, 0, false⟩,
   ⟨92, 93, 2, 2, 2, 0, false⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp007_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 42 48 1 48 1 86 2 pcp007_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od42_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od42_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 42
        86 2 48 1) :=
  pcp007_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp007_od42_s0_boxes rfl pcp007_od42_s0_ok

theorem pcp007_od43_s0_0 :
    pcp007_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od43_s0_1 :
    pcp007_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od43_s0_2 :
    pcp007_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od43_s0_3 :
    pcp007_odBoxOk 43
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od43_s0_4 :
    pcp007_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od43_s0_5 :
    pcp007_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp007_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 1, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩,
   ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp007_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 43 48 1 48 1 88 2 pcp007_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od43_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 43
        88 2 48 1) :=
  pcp007_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp007_od43_s0_boxes rfl pcp007_od43_s0_ok

theorem pcp007_od44_s0_0 :
    pcp007_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od44_s0_1 :
    pcp007_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od44_s0_2 :
    pcp007_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od44_s0_3 :
    pcp007_odBoxOk 44
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od44_s0_4 :
    pcp007_odBoxOk 44
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od44_s0_5 :
    pcp007_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 1, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨92, 93, 2, 2, 2, 1, false⟩,
   ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨94, 95, 2, 1, 1, 0, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp007_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 44 48 1 96 2 90 2 pcp007_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od44_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od44_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od44_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od44_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 44
        90 2 96 2) :=
  pcp007_oddSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp007_od44_s0_boxes rfl pcp007_od44_s0_ok

theorem pcp007_od45_s0_0 :
    pcp007_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od45_s0_1 :
    pcp007_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od45_s0_2 :
    pcp007_odBoxOk 45
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od45_s0_3 :
    pcp007_odBoxOk 45
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 1, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨94, 95, 2, 1, 1, 0, false⟩,
   ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp007_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 45 48 1 96 2 92 2 pcp007_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od45_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 45
        92 2 96 2) :=
  pcp007_oddSeg 45 92 2 (by decide) 96 2 (by decide)
    pcp007_od45_s0_boxes rfl pcp007_od45_s0_ok

theorem pcp007_od46_s0_0 :
    pcp007_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od46_s0_1 :
    pcp007_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp007_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 1, true⟩, ⟨95, 96, 2, 1, 1, 1, false⟩]
theorem pcp007_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 46 48 1 96 2 94 2 pcp007_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od46_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 46
        94 2 96 2) :=
  pcp007_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp007_od46_s0_boxes rfl pcp007_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
