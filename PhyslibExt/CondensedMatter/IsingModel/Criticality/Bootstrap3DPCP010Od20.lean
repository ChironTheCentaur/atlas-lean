/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP010Core

/-!
# Parent Odd Continuum Chunk 20 for `[517/1000,5177/10000]x[5593/4000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp010_od34_s0_0 :
    pcp010_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_1 :
    pcp010_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_2 :
    pcp010_odBoxOk 34
      ⟨143, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_3 :
    pcp010_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_4 :
    pcp010_odBoxOk 34
      ⟨147, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_5 :
    pcp010_odBoxOk 34
      ⟨149, 151, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_6 :
    pcp010_odBoxOk 34
      ⟨151, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_7 :
    pcp010_odBoxOk 34
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_8 :
    pcp010_odBoxOk 34
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_9 :
    pcp010_odBoxOk 34
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_10 :
    pcp010_odBoxOk 34
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_11 :
    pcp010_odBoxOk 34
      ⟨161, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_12 :
    pcp010_odBoxOk 34
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_13 :
    pcp010_odBoxOk 34
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_14 :
    pcp010_odBoxOk 34
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_15 :
    pcp010_odBoxOk 34
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_16 :
    pcp010_odBoxOk 34
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_17 :
    pcp010_odBoxOk 34
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od34_s0_18 :
    pcp010_odBoxOk 34
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 4, true⟩, ⟨142, 143, 4, 13, 6, 1, false⟩, ⟨143, 145, 4, 13, 8, 1, false⟩,
   ⟨145, 147, 4, 12, 7, 1, false⟩, ⟨147, 149, 4, 12, 7, 1, false⟩, ⟨149, 151, 4, 11, 8, 0, false⟩,
   ⟨151, 153, 4, 11, 7, 0, false⟩, ⟨153, 155, 4, 10, 7, 0, false⟩, ⟨155, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 7, 1, false⟩,
   ⟨165, 169, 4, 7, 7, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 34 48 1 384 8 70 2 pcp010_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od34_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od34_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 34
        70 2 384 8) :=
  pcp010_oddSeg 34 70 2 (by decide) 384 8 (by decide)
    pcp010_od34_s0_boxes rfl pcp010_od34_s0_ok

theorem pcp010_od35_s0_0 :
    pcp010_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_1 :
    pcp010_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_2 :
    pcp010_odBoxOk 35
      ⟨147, 149, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_3 :
    pcp010_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_4 :
    pcp010_odBoxOk 35
      ⟨151, 153, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_5 :
    pcp010_odBoxOk 35
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_6 :
    pcp010_odBoxOk 35
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_7 :
    pcp010_odBoxOk 35
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_8 :
    pcp010_odBoxOk 35
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_9 :
    pcp010_odBoxOk 35
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_10 :
    pcp010_odBoxOk 35
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_11 :
    pcp010_odBoxOk 35
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_12 :
    pcp010_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_13 :
    pcp010_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_14 :
    pcp010_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_15 :
    pcp010_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od35_s0_16 :
    pcp010_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp010_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 4, true⟩, ⟨146, 147, 4, 12, 6, 1, false⟩, ⟨147, 149, 4, 12, 8, 1, false⟩,
   ⟨149, 151, 4, 11, 7, 1, false⟩, ⟨151, 153, 4, 11, 8, 0, false⟩, ⟨153, 155, 4, 10, 7, 0, false⟩,
   ⟨155, 157, 4, 10, 7, 0, false⟩, ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 163, 4, 8, 6, 0, false⟩, ⟨163, 167, 4, 8, 8, 1, false⟩, ⟨167, 171, 4, 7, 7, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp010_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 35 48 1 192 4 72 2 pcp010_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od35_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od35_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 35
        72 2 192 4) :=
  pcp010_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp010_od35_s0_boxes rfl pcp010_od35_s0_ok

theorem pcp010_od36_s0_0 :
    pcp010_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_1 :
    pcp010_odBoxOk 36
      ⟨150, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_2 :
    pcp010_odBoxOk 36
      ⟨151, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_3 :
    pcp010_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_4 :
    pcp010_odBoxOk 36
      ⟨155, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_5 :
    pcp010_odBoxOk 36
      ⟨157, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_6 :
    pcp010_odBoxOk 36
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_7 :
    pcp010_odBoxOk 36
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_8 :
    pcp010_odBoxOk 36
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_9 :
    pcp010_odBoxOk 36
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_10 :
    pcp010_odBoxOk 36
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_11 :
    pcp010_odBoxOk 36
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_12 :
    pcp010_odBoxOk 36
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_13 :
    pcp010_odBoxOk 36
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_14 :
    pcp010_odBoxOk 36
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od36_s0_15 :
    pcp010_odBoxOk 36
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp010_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 8, 4, true⟩, ⟨150, 151, 4, 11, 6, 1, false⟩, ⟨151, 153, 4, 11, 7, 1, false⟩,
   ⟨153, 155, 4, 10, 7, 1, false⟩, ⟨155, 157, 4, 10, 8, 0, false⟩, ⟨157, 159, 4, 9, 7, 0, false⟩,
   ⟨159, 161, 4, 9, 7, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩, ⟨163, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp010_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 36 48 1 192 4 74 2 pcp010_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od36_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od36_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 36
        74 2 192 4) :=
  pcp010_oddSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp010_od36_s0_boxes rfl pcp010_od36_s0_ok

theorem pcp010_od37_s0_0 :
    pcp010_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_1 :
    pcp010_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_2 :
    pcp010_odBoxOk 37
      ⟨155, 157, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_3 :
    pcp010_odBoxOk 37
      ⟨157, 159, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_4 :
    pcp010_odBoxOk 37
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_5 :
    pcp010_odBoxOk 37
      ⟨161, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_6 :
    pcp010_odBoxOk 37
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_7 :
    pcp010_odBoxOk 37
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_8 :
    pcp010_odBoxOk 37
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_9 :
    pcp010_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_10 :
    pcp010_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_11 :
    pcp010_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_12 :
    pcp010_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_13 :
    pcp010_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od37_s0_14 :
    pcp010_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 4, true⟩, ⟨154, 155, 4, 10, 6, 1, false⟩, ⟨155, 157, 4, 10, 8, 1, false⟩,
   ⟨157, 159, 4, 9, 7, 1, false⟩, ⟨159, 161, 4, 9, 7, 0, false⟩, ⟨161, 163, 4, 8, 7, 0, false⟩,
   ⟨163, 165, 4, 8, 6, 0, false⟩, ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 1, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 37 48 1 384 8 76 2 pcp010_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od37_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od37_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 37
        76 2 384 8) :=
  pcp010_oddSeg 37 76 2 (by decide) 384 8 (by decide)
    pcp010_od37_s0_boxes rfl pcp010_od37_s0_ok

theorem pcp010_od38_s0_0 :
    pcp010_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_1 :
    pcp010_odBoxOk 38
      ⟨158, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_2 :
    pcp010_odBoxOk 38
      ⟨159, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_3 :
    pcp010_odBoxOk 38
      ⟨161, 163, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_4 :
    pcp010_odBoxOk 38
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_5 :
    pcp010_odBoxOk 38
      ⟨165, 167, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_6 :
    pcp010_odBoxOk 38
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_7 :
    pcp010_odBoxOk 38
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_8 :
    pcp010_odBoxOk 38
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_9 :
    pcp010_odBoxOk 38
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_10 :
    pcp010_odBoxOk 38
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_11 :
    pcp010_odBoxOk 38
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_12 :
    pcp010_odBoxOk 38
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od38_s0_13 :
    pcp010_odBoxOk 38
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 4, true⟩, ⟨158, 159, 4, 9, 6, 1, false⟩, ⟨159, 161, 4, 9, 7, 1, false⟩,
   ⟨161, 163, 4, 8, 7, 1, false⟩, ⟨163, 165, 4, 8, 7, 0, false⟩, ⟨165, 167, 4, 7, 7, 0, false⟩,
   ⟨167, 169, 4, 7, 6, 0, false⟩, ⟨169, 171, 4, 6, 6, 0, false⟩, ⟨171, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 1, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 38 48 1 384 8 78 2 pcp010_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od38_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od38_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 38
        78 2 384 8) :=
  pcp010_oddSeg 38 78 2 (by decide) 384 8 (by decide)
    pcp010_od38_s0_boxes rfl pcp010_od38_s0_ok

theorem pcp010_od39_s0_0 :
    pcp010_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_1 :
    pcp010_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_2 :
    pcp010_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_3 :
    pcp010_odBoxOk 39
      ⟨165, 167, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_4 :
    pcp010_odBoxOk 39
      ⟨167, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_5 :
    pcp010_odBoxOk 39
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_6 :
    pcp010_odBoxOk 39
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_7 :
    pcp010_odBoxOk 39
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_8 :
    pcp010_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_9 :
    pcp010_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_10 :
    pcp010_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_11 :
    pcp010_odBoxOk 39
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od39_s0_12 :
    pcp010_odBoxOk 39
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 1, true⟩, ⟨162, 163, 4, 8, 6, 1, false⟩, ⟨163, 165, 4, 8, 7, 1, false⟩,
   ⟨165, 167, 4, 7, 7, 0, false⟩, ⟨167, 169, 4, 7, 7, 0, false⟩, ⟨169, 171, 4, 6, 6, 0, false⟩,
   ⟨171, 173, 4, 6, 6, 0, false⟩, ⟨173, 175, 4, 5, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨374, 379, 8, 2, 2, 0, false⟩,
   ⟨379, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 39 48 1 384 8 80 2 pcp010_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od39_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od39_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 39
        80 2 384 8) :=
  pcp010_oddSeg 39 80 2 (by decide) 384 8 (by decide)
    pcp010_od39_s0_boxes rfl pcp010_od39_s0_ok

theorem pcp010_od40_s0_0 :
    pcp010_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_1 :
    pcp010_odBoxOk 40
      ⟨166, 167, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_2 :
    pcp010_odBoxOk 40
      ⟨167, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_3 :
    pcp010_odBoxOk 40
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_4 :
    pcp010_odBoxOk 40
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_5 :
    pcp010_odBoxOk 40
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_6 :
    pcp010_odBoxOk 40
      ⟨175, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_7 :
    pcp010_odBoxOk 40
      ⟨177, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_8 :
    pcp010_odBoxOk 40
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_9 :
    pcp010_odBoxOk 40
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_10 :
    pcp010_odBoxOk 40
      ⟨374, 379, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od40_s0_11 :
    pcp010_odBoxOk 40
      ⟨379, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 4, true⟩, ⟨166, 167, 4, 7, 6, 1, false⟩, ⟨167, 169, 4, 7, 7, 1, false⟩,
   ⟨169, 171, 4, 6, 6, 0, false⟩, ⟨171, 173, 4, 6, 6, 0, false⟩, ⟨173, 175, 4, 5, 5, 0, false⟩,
   ⟨175, 177, 4, 5, 5, 0, false⟩, ⟨177, 179, 4, 4, 4, 0, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨374, 379, 8, 2, 2, 0, false⟩, ⟨379, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 40 48 1 384 8 82 2 pcp010_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od40_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od40_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 40
        82 2 384 8) :=
  pcp010_oddSeg 40 82 2 (by decide) 384 8 (by decide)
    pcp010_od40_s0_boxes rfl pcp010_od40_s0_ok

theorem pcp010_od41_s0_0 :
    pcp010_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_1 :
    pcp010_odBoxOk 41
      ⟨170, 171, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_2 :
    pcp010_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_3 :
    pcp010_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_4 :
    pcp010_odBoxOk 41
      ⟨175, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_5 :
    pcp010_odBoxOk 41
      ⟨177, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_6 :
    pcp010_odBoxOk 41
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_7 :
    pcp010_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_8 :
    pcp010_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od41_s0_9 :
    pcp010_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 1, true⟩, ⟨170, 171, 4, 6, 6, 1, false⟩, ⟨171, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 175, 4, 5, 5, 0, false⟩, ⟨175, 177, 4, 5, 5, 0, false⟩, ⟨177, 179, 4, 4, 4, 0, false⟩,
   ⟨179, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 1, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp010_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 41 48 1 384 8 84 2 pcp010_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od41_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od41_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 41
        84 2 384 8) :=
  pcp010_oddSeg 41 84 2 (by decide) 384 8 (by decide)
    pcp010_od41_s0_boxes rfl pcp010_od41_s0_ok

theorem pcp010_od42_s0_0 :
    pcp010_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_1 :
    pcp010_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_2 :
    pcp010_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_3 :
    pcp010_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_4 :
    pcp010_odBoxOk 42
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_5 :
    pcp010_odBoxOk 42
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_6 :
    pcp010_odBoxOk 42
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_7 :
    pcp010_odBoxOk 42
      ⟨93, 95, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od42_s0_8 :
    pcp010_odBoxOk 42
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 1, false⟩,
   ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩, ⟨91, 92, 2, 3, 3, 0, false⟩,
   ⟨92, 93, 2, 2, 2, 0, false⟩, ⟨93, 95, 2, 2, 2, 1, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp010_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 42 48 1 96 2 86 2 pcp010_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od42_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od42_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 42
        86 2 96 2) :=
  pcp010_oddSeg 42 86 2 (by decide) 96 2 (by decide)
    pcp010_od42_s0_boxes rfl pcp010_od42_s0_ok

theorem pcp010_od43_s0_0 :
    pcp010_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_1 :
    pcp010_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_2 :
    pcp010_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_3 :
    pcp010_odBoxOk 43
      ⟨181, 183, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_4 :
    pcp010_odBoxOk 43
      ⟨183, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_5 :
    pcp010_odBoxOk 43
      ⟨185, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_6 :
    pcp010_odBoxOk 43
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od43_s0_7 :
    pcp010_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 1, true⟩, ⟨178, 179, 4, 4, 4, 1, false⟩, ⟨179, 181, 4, 4, 4, 1, false⟩,
   ⟨181, 183, 4, 3, 3, 0, false⟩, ⟨183, 185, 4, 3, 3, 0, false⟩, ⟨185, 187, 4, 2, 2, 0, false⟩,
   ⟨187, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp010_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 43 48 1 192 4 88 2 pcp010_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od43_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od43_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 43
        88 2 192 4) :=
  pcp010_oddSeg 43 88 2 (by decide) 192 4 (by decide)
    pcp010_od43_s0_boxes rfl pcp010_od43_s0_ok

theorem pcp010_od44_s0_0 :
    pcp010_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od44_s0_1 :
    pcp010_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od44_s0_2 :
    pcp010_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od44_s0_3 :
    pcp010_odBoxOk 44
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od44_s0_4 :
    pcp010_odBoxOk 44
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od44_s0_5 :
    pcp010_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 1, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨92, 93, 2, 2, 2, 1, false⟩,
   ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨94, 95, 2, 1, 1, 0, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp010_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 44 48 1 96 2 90 2 pcp010_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od44_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od44_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od44_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od44_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 44
        90 2 96 2) :=
  pcp010_oddSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp010_od44_s0_boxes rfl pcp010_od44_s0_ok

theorem pcp010_od45_s0_0 :
    pcp010_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od45_s0_1 :
    pcp010_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od45_s0_2 :
    pcp010_odBoxOk 45
      ⟨94, 95, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od45_s0_3 :
    pcp010_odBoxOk 45
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp010_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 1, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨94, 95, 2, 1, 1, 1, false⟩,
   ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp010_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 45 48 1 96 2 92 2 pcp010_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od45_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 45
        92 2 96 2) :=
  pcp010_oddSeg 45 92 2 (by decide) 96 2 (by decide)
    pcp010_od45_s0_boxes rfl pcp010_od45_s0_ok

theorem pcp010_od46_s0_0 :
    pcp010_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od46_s0_1 :
    pcp010_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp010_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 1, true⟩, ⟨95, 96, 2, 1, 1, 1, false⟩]
theorem pcp010_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 46 48 1 96 2 94 2 pcp010_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od46_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 46
        94 2 96 2) :=
  pcp010_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp010_od46_s0_boxes rfl pcp010_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
