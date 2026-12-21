/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP129Core

/-!
# Parent Odd Continuum Chunk 13 for `[64/125,2051/4000]x[103/80,1031/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp129_od36_s0_0 :
    pcp129_odBoxOk 36
      ⟨74, 75, 2, 11, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_1 :
    pcp129_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_2 :
    pcp129_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_3 :
    pcp129_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_4 :
    pcp129_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_5 :
    pcp129_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_6 :
    pcp129_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od36_s0_7 :
    pcp129_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 6, 0, true⟩, ⟨75, 76, 2, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 7, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 36 48 1 48 1 74 2 pcp129_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od36_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 36
        74 2 48 1) :=
  pcp129_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp129_od36_s0_boxes rfl pcp129_od36_s0_ok

theorem pcp129_od37_s0_0 :
    pcp129_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_1 :
    pcp129_odBoxOk 37
      ⟨77, 78, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_2 :
    pcp129_odBoxOk 37
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_3 :
    pcp129_odBoxOk 37
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_4 :
    pcp129_odBoxOk 37
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_5 :
    pcp129_odBoxOk 37
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_6 :
    pcp129_odBoxOk 37
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od37_s0_7 :
    pcp129_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp129_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 37 48 1 96 2 76 2 pcp129_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od37_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od37_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 37
        76 2 96 2) :=
  pcp129_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp129_od37_s0_boxes rfl pcp129_od37_s0_ok

theorem pcp129_od38_s0_0 :
    pcp129_odBoxOk 38
      ⟨78, 79, 2, 9, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od38_s0_1 :
    pcp129_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od38_s0_2 :
    pcp129_odBoxOk 38
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od38_s0_3 :
    pcp129_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od38_s0_4 :
    pcp129_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od38_s0_5 :
    pcp129_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od38_s0_6 :
    pcp129_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 6, 0, true⟩, ⟨79, 80, 2, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 38 48 1 48 1 78 2 pcp129_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od38_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 38
        78 2 48 1) :=
  pcp129_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp129_od38_s0_boxes rfl pcp129_od38_s0_ok

theorem pcp129_od39_s0_0 :
    pcp129_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od39_s0_1 :
    pcp129_odBoxOk 39
      ⟨81, 82, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od39_s0_2 :
    pcp129_odBoxOk 39
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od39_s0_3 :
    pcp129_odBoxOk 39
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od39_s0_4 :
    pcp129_odBoxOk 39
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od39_s0_5 :
    pcp129_odBoxOk 39
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 39 48 1 48 1 80 2 pcp129_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od39_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od39_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 39
        80 2 48 1) :=
  pcp129_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp129_od39_s0_boxes rfl pcp129_od39_s0_ok

theorem pcp129_od40_s0_0 :
    pcp129_odBoxOk 40
      ⟨82, 83, 2, 7, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od40_s0_1 :
    pcp129_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od40_s0_2 :
    pcp129_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od40_s0_3 :
    pcp129_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od40_s0_4 :
    pcp129_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od40_s0_5 :
    pcp129_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 5, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 40 48 1 48 1 82 2 pcp129_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od40_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 40
        82 2 48 1) :=
  pcp129_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp129_od40_s0_boxes rfl pcp129_od40_s0_ok

theorem pcp129_od41_s0_0 :
    pcp129_odBoxOk 41
      ⟨84, 85, 2, 6, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od41_s0_1 :
    pcp129_odBoxOk 41
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od41_s0_2 :
    pcp129_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od41_s0_3 :
    pcp129_odBoxOk 41
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od41_s0_4 :
    pcp129_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 5, 0, true⟩, ⟨85, 86, 2, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 41 48 1 48 1 84 2 pcp129_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od41_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od41_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 41
        84 2 48 1) :=
  pcp129_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp129_od41_s0_boxes rfl pcp129_od41_s0_ok

theorem pcp129_od42_s0_0 :
    pcp129_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od42_s0_1 :
    pcp129_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od42_s0_2 :
    pcp129_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od42_s0_3 :
    pcp129_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od42_s0_4 :
    pcp129_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp129_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp129_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 42 48 1 48 1 86 2 pcp129_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od42_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 42
        86 2 48 1) :=
  pcp129_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp129_od42_s0_boxes rfl pcp129_od42_s0_ok

theorem pcp129_od43_s0_0 :
    pcp129_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od43_s0_1 :
    pcp129_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od43_s0_2 :
    pcp129_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od43_s0_3 :
    pcp129_odBoxOk 43
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp129_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp129_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 43 48 1 48 1 88 2 pcp129_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od43_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od43_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 43
        88 2 48 1) :=
  pcp129_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp129_od43_s0_boxes rfl pcp129_od43_s0_ok

theorem pcp129_od44_s0_0 :
    pcp129_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od44_s0_1 :
    pcp129_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od44_s0_2 :
    pcp129_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od44_s0_3 :
    pcp129_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp129_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp129_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 44 48 1 48 1 90 2 pcp129_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od44_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 44
        90 2 48 1) :=
  pcp129_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp129_od44_s0_boxes rfl pcp129_od44_s0_ok

theorem pcp129_od45_s0_0 :
    pcp129_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od45_s0_1 :
    pcp129_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp129_od45_s0_2 :
    pcp129_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp129_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp129_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 45 48 1 48 1 92 2 pcp129_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od45_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 45
        92 2 48 1) :=
  pcp129_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp129_od45_s0_boxes rfl pcp129_od45_s0_ok

theorem pcp129_od46_s0_0 :
    pcp129_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp129_od46_s0_1 :
    pcp129_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp129_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp129_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp129_pPos pcp129_pNeg pcp129_pPosCol pcp129_pNegCol
      2048 2051 5150 5155 4000 46 48 1 96 2 94 2 pcp129_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp129_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp129_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp129_od46_s0 :
    OnRect 2048 2051 5150 5155 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp129_alpha 48 1 46
        94 2 96 2) :=
  pcp129_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp129_od46_s0_boxes rfl pcp129_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
