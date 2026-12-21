/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP011Core

/-!
# Parent Odd Continuum Chunk 20 for `[517/1000,324/625]x[2793/2000,559/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp011_od35_s0_0 :
    pcp011_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_1 :
    pcp011_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_2 :
    pcp011_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_3 :
    pcp011_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_4 :
    pcp011_odBoxOk 35
      ⟨151, 153, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_5 :
    pcp011_odBoxOk 35
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_6 :
    pcp011_odBoxOk 35
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_7 :
    pcp011_odBoxOk 35
      ⟨157, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_8 :
    pcp011_odBoxOk 35
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_9 :
    pcp011_odBoxOk 35
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_10 :
    pcp011_odBoxOk 35
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_11 :
    pcp011_odBoxOk 35
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_12 :
    pcp011_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_13 :
    pcp011_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_14 :
    pcp011_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_15 :
    pcp011_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od35_s0_16 :
    pcp011_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp011_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 1, true⟩, ⟨146, 147, 4, 12, 6, 1, false⟩, ⟨147, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 151, 4, 11, 6, 1, false⟩, ⟨151, 153, 4, 11, 8, 0, false⟩, ⟨153, 155, 4, 10, 7, 0, false⟩,
   ⟨155, 157, 4, 10, 7, 0, false⟩, ⟨157, 159, 4, 9, 7, 0, false⟩, ⟨159, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 163, 4, 8, 6, 0, false⟩, ⟨163, 167, 4, 8, 8, 1, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩,
   ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 1, false⟩]
theorem pcp011_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 35 48 1 192 4 72 2 pcp011_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od35_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od35_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 35
        72 2 192 4) :=
  pcp011_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp011_od35_s0_boxes rfl pcp011_od35_s0_ok

theorem pcp011_od36_s0_0 :
    pcp011_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_1 :
    pcp011_odBoxOk 36
      ⟨75, 76, 2, 11, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_2 :
    pcp011_odBoxOk 36
      ⟨76, 77, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_3 :
    pcp011_odBoxOk 36
      ⟨77, 78, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_4 :
    pcp011_odBoxOk 36
      ⟨78, 79, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_5 :
    pcp011_odBoxOk 36
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_6 :
    pcp011_odBoxOk 36
      ⟨40, 41, 1, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_7 :
    pcp011_odBoxOk 36
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_8 :
    pcp011_odBoxOk 36
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_9 :
    pcp011_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_10 :
    pcp011_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_11 :
    pcp011_odBoxOk 36
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_12 :
    pcp011_odBoxOk 36
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od36_s0_13 :
    pcp011_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨75, 76, 2, 11, 9, 1, false⟩, ⟨76, 77, 2, 10, 7, 1, false⟩,
   ⟨77, 78, 2, 10, 7, 0, false⟩, ⟨78, 79, 2, 9, 7, 0, false⟩, ⟨79, 80, 2, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 8, 1, false⟩, ⟨41, 42, 1, 7, 7, 1, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp011_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 36 48 1 48 1 74 2 pcp011_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od36_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od36_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 36
        74 2 48 1) :=
  pcp011_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp011_od36_s0_boxes rfl pcp011_od36_s0_ok

theorem pcp011_od37_s0_0 :
    pcp011_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_1 :
    pcp011_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_2 :
    pcp011_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_3 :
    pcp011_odBoxOk 37
      ⟨157, 159, 4, 9, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_4 :
    pcp011_odBoxOk 37
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_5 :
    pcp011_odBoxOk 37
      ⟨161, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_6 :
    pcp011_odBoxOk 37
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_7 :
    pcp011_odBoxOk 37
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_8 :
    pcp011_odBoxOk 37
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_9 :
    pcp011_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_10 :
    pcp011_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_11 :
    pcp011_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_12 :
    pcp011_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_13 :
    pcp011_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od37_s0_14 :
    pcp011_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 1, true⟩, ⟨154, 155, 4, 10, 6, 1, false⟩, ⟨155, 157, 4, 10, 7, 1, false⟩,
   ⟨157, 159, 4, 9, 9, 0, false⟩, ⟨159, 161, 4, 9, 7, 0, false⟩, ⟨161, 163, 4, 8, 7, 0, false⟩,
   ⟨163, 165, 4, 8, 7, 0, false⟩, ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 1, false⟩, ⟨173, 177, 4, 5, 5, 1, false⟩, ⟨177, 181, 4, 4, 4, 1, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp011_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 37 48 1 384 8 76 2 pcp011_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od37_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od37_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 37
        76 2 384 8) :=
  pcp011_oddSeg 37 76 2 (by decide) 384 8 (by decide)
    pcp011_od37_s0_boxes rfl pcp011_od37_s0_ok

theorem pcp011_od38_s0_0 :
    pcp011_odBoxOk 38
      ⟨78, 79, 2, 9, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_1 :
    pcp011_odBoxOk 38
      ⟨79, 80, 2, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_2 :
    pcp011_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_3 :
    pcp011_odBoxOk 38
      ⟨81, 82, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_4 :
    pcp011_odBoxOk 38
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_5 :
    pcp011_odBoxOk 38
      ⟨83, 85, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_6 :
    pcp011_odBoxOk 38
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_7 :
    pcp011_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_8 :
    pcp011_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_9 :
    pcp011_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od38_s0_10 :
    pcp011_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp011_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 9, 1, true⟩, ⟨79, 80, 2, 9, 8, 1, false⟩, ⟨80, 81, 2, 8, 6, 1, false⟩,
   ⟨81, 82, 2, 8, 7, 0, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩, ⟨83, 85, 2, 7, 7, 1, false⟩,
   ⟨85, 87, 2, 6, 6, 1, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 1, false⟩]
theorem pcp011_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 38 48 1 96 2 78 2 pcp011_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od38_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od38_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 38
        78 2 96 2) :=
  pcp011_oddSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp011_od38_s0_boxes rfl pcp011_od38_s0_ok

theorem pcp011_od39_s0_0 :
    pcp011_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_1 :
    pcp011_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_2 :
    pcp011_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_3 :
    pcp011_odBoxOk 39
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_4 :
    pcp011_odBoxOk 39
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_5 :
    pcp011_odBoxOk 39
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_6 :
    pcp011_odBoxOk 39
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_7 :
    pcp011_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_8 :
    pcp011_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_9 :
    pcp011_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_10 :
    pcp011_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od39_s0_11 :
    pcp011_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 3, true⟩, ⟨81, 82, 2, 8, 8, 1, false⟩, ⟨82, 83, 2, 7, 6, 1, false⟩,
   ⟨83, 84, 2, 7, 7, 0, false⟩, ⟨84, 85, 2, 6, 6, 0, false⟩, ⟨85, 86, 2, 6, 6, 0, false⟩,
   ⟨86, 87, 2, 5, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 1, false⟩, ⟨89, 91, 2, 4, 4, 1, false⟩,
   ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp011_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 39 48 1 192 4 80 2 pcp011_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od39_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od39_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 39
        80 2 192 4) :=
  pcp011_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp011_od39_s0_boxes rfl pcp011_od39_s0_ok

theorem pcp011_od40_s0_0 :
    pcp011_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_1 :
    pcp011_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_2 :
    pcp011_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_3 :
    pcp011_odBoxOk 40
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_4 :
    pcp011_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_5 :
    pcp011_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_6 :
    pcp011_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_7 :
    pcp011_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od40_s0_8 :
    pcp011_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 1, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨84, 85, 2, 6, 6, 0, false⟩,
   ⟨85, 86, 2, 6, 6, 0, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp011_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 40 48 1 48 1 82 2 pcp011_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od40_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od40_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 40
        82 2 48 1) :=
  pcp011_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp011_od40_s0_boxes rfl pcp011_od40_s0_ok

theorem pcp011_od41_s0_0 :
    pcp011_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_1 :
    pcp011_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_2 :
    pcp011_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_3 :
    pcp011_odBoxOk 41
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_4 :
    pcp011_odBoxOk 41
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_5 :
    pcp011_odBoxOk 41
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_6 :
    pcp011_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_7 :
    pcp011_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od41_s0_8 :
    pcp011_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp011_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨88, 89, 2, 4, 4, 0, false⟩, ⟨89, 90, 2, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp011_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 41 48 1 48 1 84 2 pcp011_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od41_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od41_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 41
        84 2 48 1) :=
  pcp011_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp011_od41_s0_boxes rfl pcp011_od41_s0_ok

theorem pcp011_od42_s0_0 :
    pcp011_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od42_s0_1 :
    pcp011_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od42_s0_2 :
    pcp011_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od42_s0_3 :
    pcp011_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od42_s0_4 :
    pcp011_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od42_s0_5 :
    pcp011_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od42_s0_6 :
    pcp011_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 0, false⟩,
   ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp011_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 42 48 1 48 1 86 2 pcp011_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od42_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od42_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 42
        86 2 48 1) :=
  pcp011_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp011_od42_s0_boxes rfl pcp011_od42_s0_ok

theorem pcp011_od43_s0_0 :
    pcp011_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp011_od43_s0_1 :
    pcp011_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od43_s0_2 :
    pcp011_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od43_s0_3 :
    pcp011_odBoxOk 43
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od43_s0_4 :
    pcp011_odBoxOk 43
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od43_s0_5 :
    pcp011_odBoxOk 43
      ⟨93, 95, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od43_s0_6 :
    pcp011_odBoxOk 43
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩,
   ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨92, 93, 2, 2, 2, 0, false⟩, ⟨93, 95, 2, 2, 2, 1, false⟩,
   ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp011_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 43 48 1 96 2 88 2 pcp011_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od43_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od43_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 43
        88 2 96 2) :=
  pcp011_oddSeg 43 88 2 (by decide) 96 2 (by decide)
    pcp011_od43_s0_boxes rfl pcp011_od43_s0_ok

theorem pcp011_od44_s0_0 :
    pcp011_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od44_s0_1 :
    pcp011_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od44_s0_2 :
    pcp011_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od44_s0_3 :
    pcp011_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od44_s0_4 :
    pcp011_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 1, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨92, 93, 2, 2, 2, 0, false⟩,
   ⟨93, 95, 2, 2, 2, 1, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp011_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 44 48 1 96 2 90 2 pcp011_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od44_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od44_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od44_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 44
        90 2 96 2) :=
  pcp011_oddSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp011_od44_s0_boxes rfl pcp011_od44_s0_ok

theorem pcp011_od45_s0_0 :
    pcp011_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp011_od45_s0_1 :
    pcp011_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp011_od45_s0_2 :
    pcp011_odBoxOk 45
      ⟨94, 95, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem pcp011_od45_s0_3 :
    pcp011_odBoxOk 45
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp011_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨94, 95, 2, 1, 1, 0, false⟩,
   ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp011_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 45 48 1 96 2 92 2 pcp011_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od45_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 45
        92 2 96 2) :=
  pcp011_oddSeg 45 92 2 (by decide) 96 2 (by decide)
    pcp011_od45_s0_boxes rfl pcp011_od45_s0_ok

theorem pcp011_od46_s0_0 :
    pcp011_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp011_od46_s0_1 :
    pcp011_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp011_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 1, true⟩, ⟨95, 96, 2, 1, 1, 1, false⟩]
theorem pcp011_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp011_pPos pcp011_pNeg pcp011_pPosCol pcp011_pNegCol
      5170 5184 13965 13975 10000 46 48 1 96 2 94 2 pcp011_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp011_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp011_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp011_od46_s0 :
    OnRect 5170 5184 13965 13975 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp011_alpha 48 1 46
        94 2 96 2) :=
  pcp011_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp011_od46_s0_boxes rfl pcp011_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
