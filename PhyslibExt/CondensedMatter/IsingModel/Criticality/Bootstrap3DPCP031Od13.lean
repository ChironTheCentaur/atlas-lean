/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP031Core

/-!
# Parent Odd Continuum Chunk 13 for `[5177/10000,324/625]x[2797/2000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp031_od36_s0_0 :
    pcp031_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_1 :
    pcp031_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_2 :
    pcp031_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_3 :
    pcp031_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_4 :
    pcp031_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_5 :
    pcp031_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_6 :
    pcp031_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od36_s0_7 :
    pcp031_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp031_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 42, 1, 8, 7, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp031_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 36 48 1 48 1 74 2 pcp031_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od36_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 36
        74 2 48 1) :=
  pcp031_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp031_od36_s0_boxes rfl pcp031_od36_s0_ok

theorem pcp031_od37_s0_0 :
    pcp031_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_1 :
    pcp031_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_2 :
    pcp031_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_3 :
    pcp031_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_4 :
    pcp031_odBoxOk 37
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_5 :
    pcp031_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_6 :
    pcp031_odBoxOk 37
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_7 :
    pcp031_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_8 :
    pcp031_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_9 :
    pcp031_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od37_s0_10 :
    pcp031_odBoxOk 37
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp031_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨154, 155, 4, 10, 5, 0, false⟩, ⟨155, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 8, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp031_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 37 48 1 192 4 76 2 pcp031_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od37_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 37
        76 2 192 4) :=
  pcp031_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp031_od37_s0_boxes rfl pcp031_od37_s0_ok

theorem pcp031_od38_s0_0 :
    pcp031_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od38_s0_1 :
    pcp031_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od38_s0_2 :
    pcp031_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od38_s0_3 :
    pcp031_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od38_s0_4 :
    pcp031_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od38_s0_5 :
    pcp031_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od38_s0_6 :
    pcp031_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp031_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 6, 0, true⟩, ⟨79, 80, 2, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp031_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 38 48 1 48 1 78 2 pcp031_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od38_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 38
        78 2 48 1) :=
  pcp031_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp031_od38_s0_boxes rfl pcp031_od38_s0_ok

theorem pcp031_od39_s0_0 :
    pcp031_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_1 :
    pcp031_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_2 :
    pcp031_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_3 :
    pcp031_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_4 :
    pcp031_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_5 :
    pcp031_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_6 :
    pcp031_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_7 :
    pcp031_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od39_s0_8 :
    pcp031_odBoxOk 39
      ⟨185, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp031_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 5, 0, false⟩, ⟨163, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 7, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 1, false⟩]
theorem pcp031_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 39 48 1 192 4 80 2 pcp031_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od39_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 39
        80 2 192 4) :=
  pcp031_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp031_od39_s0_boxes rfl pcp031_od39_s0_ok

theorem pcp031_od40_s0_0 :
    pcp031_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od40_s0_1 :
    pcp031_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od40_s0_2 :
    pcp031_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od40_s0_3 :
    pcp031_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od40_s0_4 :
    pcp031_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od40_s0_5 :
    pcp031_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp031_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 6, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp031_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 40 48 1 48 1 82 2 pcp031_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od40_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 40
        82 2 48 1) :=
  pcp031_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp031_od40_s0_boxes rfl pcp031_od40_s0_ok

theorem pcp031_od41_s0_0 :
    pcp031_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_1 :
    pcp031_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_2 :
    pcp031_odBoxOk 41
      ⟨171, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_3 :
    pcp031_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_4 :
    pcp031_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_5 :
    pcp031_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_6 :
    pcp031_odBoxOk 41
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od41_s0_7 :
    pcp031_odBoxOk 41
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp031_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 5, 0, true⟩, ⟨170, 171, 4, 6, 5, 0, false⟩, ⟨171, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp031_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 41 48 1 384 8 84 2 pcp031_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od41_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 41
        84 2 384 8) :=
  pcp031_oddSeg 41 84 2 (by decide) 384 8 (by decide)
    pcp031_od41_s0_boxes rfl pcp031_od41_s0_ok

theorem pcp031_od42_s0_0 :
    pcp031_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od42_s0_1 :
    pcp031_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od42_s0_2 :
    pcp031_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od42_s0_3 :
    pcp031_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od42_s0_4 :
    pcp031_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp031_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp031_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 42 48 1 48 1 86 2 pcp031_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od42_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 42
        86 2 48 1) :=
  pcp031_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp031_od42_s0_boxes rfl pcp031_od42_s0_ok

theorem pcp031_od43_s0_0 :
    pcp031_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od43_s0_1 :
    pcp031_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od43_s0_2 :
    pcp031_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od43_s0_3 :
    pcp031_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od43_s0_4 :
    pcp031_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od43_s0_5 :
    pcp031_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp031_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 0, false⟩, ⟨179, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp031_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 43 48 1 384 8 88 2 pcp031_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od43_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 43
        88 2 384 8) :=
  pcp031_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp031_od43_s0_boxes rfl pcp031_od43_s0_ok

theorem pcp031_od44_s0_0 :
    pcp031_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od44_s0_1 :
    pcp031_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od44_s0_2 :
    pcp031_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od44_s0_3 :
    pcp031_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp031_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp031_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 44 48 1 48 1 90 2 pcp031_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od44_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 44
        90 2 48 1) :=
  pcp031_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp031_od44_s0_boxes rfl pcp031_od44_s0_ok

theorem pcp031_od45_s0_0 :
    pcp031_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od45_s0_1 :
    pcp031_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od45_s0_2 :
    pcp031_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp031_od45_s0_3 :
    pcp031_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp031_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨186, 187, 4, 2, 2, 0, false⟩, ⟨187, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp031_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 45 48 1 192 4 92 2 pcp031_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od45_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 45
        92 2 192 4) :=
  pcp031_oddSeg 45 92 2 (by decide) 192 4 (by decide)
    pcp031_od45_s0_boxes rfl pcp031_od45_s0_ok

theorem pcp031_od46_s0_0 :
    pcp031_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp031_od46_s0_1 :
    pcp031_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp031_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp031_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp031_pPos pcp031_pNeg pcp031_pPosCol pcp031_pNegCol
      5177 5184 13985 13990 10000 46 48 1 96 2 94 2 pcp031_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp031_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp031_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp031_od46_s0 :
    OnRect 5177 5184 13985 13990 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp031_alpha 48 1 46
        94 2 96 2) :=
  pcp031_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp031_od46_s0_boxes rfl pcp031_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
