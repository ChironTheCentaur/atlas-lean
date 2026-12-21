/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP001Core

/-!
# Parent Odd Continuum Chunk 18 for `[103/200,517/1000]x[32/25,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp001_od36_s0_0 :
    pcp001_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_1 :
    pcp001_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_2 :
    pcp001_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_3 :
    pcp001_odBoxOk 36
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_4 :
    pcp001_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_5 :
    pcp001_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_6 :
    pcp001_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_7 :
    pcp001_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_8 :
    pcp001_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_9 :
    pcp001_odBoxOk 36
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od36_s0_10 :
    pcp001_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨75, 76, 2, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 7, 1, false⟩,
   ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp001_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 36 48 1 48 1 74 2 pcp001_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od36_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od36_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 36
        74 2 48 1) :=
  pcp001_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp001_od36_s0_boxes rfl pcp001_od36_s0_ok

theorem pcp001_od37_s0_0 :
    pcp001_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_1 :
    pcp001_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_2 :
    pcp001_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_3 :
    pcp001_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_4 :
    pcp001_odBoxOk 37
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_5 :
    pcp001_odBoxOk 37
      ⟨163, 167, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_6 :
    pcp001_odBoxOk 37
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_7 :
    pcp001_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_8 :
    pcp001_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_9 :
    pcp001_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_10 :
    pcp001_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od37_s0_11 :
    pcp001_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp001_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 0, true⟩, ⟨154, 155, 4, 10, 5, 1, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩,
   ⟨157, 159, 4, 9, 6, 1, false⟩, ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 7, 1, false⟩,
   ⟨167, 171, 4, 7, 6, 1, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp001_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 37 48 1 192 4 76 2 pcp001_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od37_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 37
        76 2 192 4) :=
  pcp001_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp001_od37_s0_boxes rfl pcp001_od37_s0_ok

theorem pcp001_od38_s0_0 :
    pcp001_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_1 :
    pcp001_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_2 :
    pcp001_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_3 :
    pcp001_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_4 :
    pcp001_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_5 :
    pcp001_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_6 :
    pcp001_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_7 :
    pcp001_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od38_s0_8 :
    pcp001_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 4, true⟩, ⟨79, 80, 2, 9, 6, 1, false⟩, ⟨40, 41, 1, 8, 7, 1, false⟩,
   ⟨41, 42, 1, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 47, 1, 3, 3, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp001_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 38 48 1 48 1 78 2 pcp001_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od38_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od38_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 38
        78 2 48 1) :=
  pcp001_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp001_od38_s0_boxes rfl pcp001_od38_s0_ok

theorem pcp001_od39_s0_0 :
    pcp001_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_1 :
    pcp001_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_2 :
    pcp001_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_3 :
    pcp001_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_4 :
    pcp001_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_5 :
    pcp001_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_6 :
    pcp001_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_7 :
    pcp001_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_8 :
    pcp001_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od39_s0_9 :
    pcp001_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 7, 0, true⟩, ⟨162, 163, 4, 8, 5, 1, false⟩, ⟨163, 165, 4, 8, 6, 1, false⟩,
   ⟨165, 169, 4, 7, 7, 1, false⟩, ⟨169, 173, 4, 6, 6, 1, false⟩, ⟨173, 177, 4, 5, 5, 1, false⟩,
   ⟨177, 181, 4, 4, 4, 1, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp001_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 39 48 1 384 8 80 2 pcp001_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od39_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 39
        80 2 384 8) :=
  pcp001_oddSeg 39 80 2 (by decide) 384 8 (by decide)
    pcp001_od39_s0_boxes rfl pcp001_od39_s0_ok

theorem pcp001_od40_s0_0 :
    pcp001_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp001_od40_s0_1 :
    pcp001_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od40_s0_2 :
    pcp001_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od40_s0_3 :
    pcp001_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od40_s0_4 :
    pcp001_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od40_s0_5 :
    pcp001_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od40_s0_6 :
    pcp001_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp001_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 4, true⟩, ⟨83, 84, 2, 7, 6, 1, false⟩, ⟨42, 43, 1, 6, 6, 1, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp001_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 40 48 1 48 1 82 2 pcp001_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od40_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 40
        82 2 48 1) :=
  pcp001_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp001_od40_s0_boxes rfl pcp001_od40_s0_ok

theorem pcp001_od41_s0_0 :
    pcp001_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_1 :
    pcp001_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_2 :
    pcp001_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_3 :
    pcp001_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_4 :
    pcp001_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_5 :
    pcp001_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_6 :
    pcp001_odBoxOk 41
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od41_s0_7 :
    pcp001_odBoxOk 41
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 1, false⟩, ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 1, false⟩,
   ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp001_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 41 48 1 192 4 84 2 pcp001_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od41_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 41
        84 2 192 4) :=
  pcp001_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp001_od41_s0_boxes rfl pcp001_od41_s0_ok

theorem pcp001_od42_s0_0 :
    pcp001_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp001_od42_s0_1 :
    pcp001_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od42_s0_2 :
    pcp001_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od42_s0_3 :
    pcp001_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od42_s0_4 :
    pcp001_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od42_s0_5 :
    pcp001_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp001_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 42 48 1 48 1 86 2 pcp001_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od42_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 42
        86 2 48 1) :=
  pcp001_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp001_od42_s0_boxes rfl pcp001_od42_s0_ok

theorem pcp001_od43_s0_0 :
    pcp001_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp001_od43_s0_1 :
    pcp001_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od43_s0_2 :
    pcp001_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od43_s0_3 :
    pcp001_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od43_s0_4 :
    pcp001_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od43_s0_5 :
    pcp001_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp001_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 1, false⟩]
theorem pcp001_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 43 48 1 192 4 88 2 pcp001_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od43_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 43
        88 2 192 4) :=
  pcp001_oddSeg 43 88 2 (by decide) 192 4 (by decide)
    pcp001_od43_s0_boxes rfl pcp001_od43_s0_ok

theorem pcp001_od44_s0_0 :
    pcp001_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 3, true⟩ = true := by
  decide +kernel
theorem pcp001_od44_s0_1 :
    pcp001_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od44_s0_2 :
    pcp001_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp001_od44_s0_3 :
    pcp001_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 3, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp001_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 44 48 1 48 1 90 2 pcp001_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od44_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 44
        90 2 48 1) :=
  pcp001_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp001_od44_s0_boxes rfl pcp001_od44_s0_ok

theorem pcp001_od45_s0_0 :
    pcp001_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp001_od45_s0_1 :
    pcp001_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp001_od45_s0_2 :
    pcp001_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp001_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 45 48 1 48 1 92 2 pcp001_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od45_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 45
        92 2 48 1) :=
  pcp001_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp001_od45_s0_boxes rfl pcp001_od45_s0_ok

theorem pcp001_od46_s0_0 :
    pcp001_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 3, true⟩ = true := by
  decide +kernel
theorem pcp001_od46_s0_1 :
    pcp001_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp001_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 3, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp001_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp001_pPos pcp001_pNeg pcp001_pPosCol pcp001_pNegCol
      515 517 1280 1290 1000 46 48 1 96 2 94 2 pcp001_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp001_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp001_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp001_od46_s0 :
    OnRect 515 517 1280 1290 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp001_alpha 48 1 46
        94 2 96 2) :=
  pcp001_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp001_od46_s0_boxes rfl pcp001_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
