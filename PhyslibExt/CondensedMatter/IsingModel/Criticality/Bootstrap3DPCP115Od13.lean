/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP115Core

/-!
# Parent Odd Continuum Chunk 13 for `[4141/8000,2071/4000]x[2799/2000,13999/10000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp115_od35_s0_0 :
    pcp115_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_1 :
    pcp115_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_2 :
    pcp115_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_3 :
    pcp115_odBoxOk 35
      ⟨149, 153, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_4 :
    pcp115_odBoxOk 35
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_5 :
    pcp115_odBoxOk 35
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_6 :
    pcp115_odBoxOk 35
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_7 :
    pcp115_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_8 :
    pcp115_odBoxOk 35
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_9 :
    pcp115_odBoxOk 35
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od35_s0_10 :
    pcp115_odBoxOk 35
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp115_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨146, 147, 4, 12, 5, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 8, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 177, 4, 6, 6, 0, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp115_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 35 48 1 384 8 72 2 pcp115_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od35_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od35_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 35
        72 2 384 8) :=
  pcp115_oddSeg 35 72 2 (by decide) 384 8 (by decide)
    pcp115_od35_s0_boxes rfl pcp115_od35_s0_ok

theorem pcp115_od36_s0_0 :
    pcp115_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_1 :
    pcp115_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_2 :
    pcp115_odBoxOk 36
      ⟨38, 39, 1, 10, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_3 :
    pcp115_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_4 :
    pcp115_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_5 :
    pcp115_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_6 :
    pcp115_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_7 :
    pcp115_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_8 :
    pcp115_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od36_s0_9 :
    pcp115_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp115_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 9, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp115_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 36 48 1 48 1 74 2 pcp115_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od36_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od36_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 36
        74 2 48 1) :=
  pcp115_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp115_od36_s0_boxes rfl pcp115_od36_s0_ok

theorem pcp115_od37_s0_0 :
    pcp115_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_1 :
    pcp115_odBoxOk 37
      ⟨77, 78, 2, 10, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_2 :
    pcp115_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_3 :
    pcp115_odBoxOk 37
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_4 :
    pcp115_odBoxOk 37
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_5 :
    pcp115_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_6 :
    pcp115_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_7 :
    pcp115_odBoxOk 37
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_8 :
    pcp115_odBoxOk 37
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od37_s0_9 :
    pcp115_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp115_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 10, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 7, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp115_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 37 48 1 192 4 76 2 pcp115_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od37_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od37_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 37
        76 2 192 4) :=
  pcp115_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp115_od37_s0_boxes rfl pcp115_od37_s0_ok

theorem pcp115_od38_s0_0 :
    pcp115_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_1 :
    pcp115_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_2 :
    pcp115_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_3 :
    pcp115_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_4 :
    pcp115_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_5 :
    pcp115_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_6 :
    pcp115_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_7 :
    pcp115_odBoxOk 38
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od38_s0_8 :
    pcp115_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 0, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp115_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 38 48 1 48 1 78 2 pcp115_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od38_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od38_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 38
        78 2 48 1) :=
  pcp115_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp115_od38_s0_boxes rfl pcp115_od38_s0_ok

theorem pcp115_od39_s0_0 :
    pcp115_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_1 :
    pcp115_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_2 :
    pcp115_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_3 :
    pcp115_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_4 :
    pcp115_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_5 :
    pcp115_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_6 :
    pcp115_odBoxOk 39
      ⟨89, 93, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od39_s0_7 :
    pcp115_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp115_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 8, 0, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 93, 2, 4, 4, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp115_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 39 48 1 96 2 80 2 pcp115_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od39_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od39_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 39
        80 2 96 2) :=
  pcp115_oddSeg 39 80 2 (by decide) 96 2 (by decide)
    pcp115_od39_s0_boxes rfl pcp115_od39_s0_ok

theorem pcp115_od40_s0_0 :
    pcp115_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_1 :
    pcp115_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_2 :
    pcp115_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_3 :
    pcp115_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_4 :
    pcp115_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_5 :
    pcp115_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_6 :
    pcp115_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od40_s0_7 :
    pcp115_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp115_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 40 48 1 48 1 82 2 pcp115_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od40_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od40_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 40
        82 2 48 1) :=
  pcp115_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp115_od40_s0_boxes rfl pcp115_od40_s0_ok

theorem pcp115_od41_s0_0 :
    pcp115_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od41_s0_1 :
    pcp115_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od41_s0_2 :
    pcp115_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od41_s0_3 :
    pcp115_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od41_s0_4 :
    pcp115_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od41_s0_5 :
    pcp115_odBoxOk 41
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp115_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp115_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 41 48 1 48 1 84 2 pcp115_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od41_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od41_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 41
        84 2 48 1) :=
  pcp115_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp115_od41_s0_boxes rfl pcp115_od41_s0_ok

theorem pcp115_od42_s0_0 :
    pcp115_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od42_s0_1 :
    pcp115_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od42_s0_2 :
    pcp115_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od42_s0_3 :
    pcp115_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od42_s0_4 :
    pcp115_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od42_s0_5 :
    pcp115_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp115_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 42 48 1 48 1 86 2 pcp115_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od42_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 42
        86 2 48 1) :=
  pcp115_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp115_od42_s0_boxes rfl pcp115_od42_s0_ok

theorem pcp115_od43_s0_0 :
    pcp115_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od43_s0_1 :
    pcp115_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od43_s0_2 :
    pcp115_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od43_s0_3 :
    pcp115_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od43_s0_4 :
    pcp115_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp115_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 43 48 1 48 1 88 2 pcp115_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od43_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 43
        88 2 48 1) :=
  pcp115_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp115_od43_s0_boxes rfl pcp115_od43_s0_ok

theorem pcp115_od44_s0_0 :
    pcp115_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od44_s0_1 :
    pcp115_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od44_s0_2 :
    pcp115_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od44_s0_3 :
    pcp115_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp115_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 44 48 1 48 1 90 2 pcp115_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od44_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 44
        90 2 48 1) :=
  pcp115_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp115_od44_s0_boxes rfl pcp115_od44_s0_ok

theorem pcp115_od45_s0_0 :
    pcp115_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od45_s0_1 :
    pcp115_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp115_od45_s0_2 :
    pcp115_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp115_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 45 48 1 48 1 92 2 pcp115_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od45_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 45
        92 2 48 1) :=
  pcp115_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp115_od45_s0_boxes rfl pcp115_od45_s0_ok

theorem pcp115_od46_s0_0 :
    pcp115_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp115_od46_s0_1 :
    pcp115_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp115_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp115_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp115_pPos pcp115_pNeg pcp115_pPosCol pcp115_pNegCol
      20705 20710 55980 55996 40000 46 48 1 96 2 94 2 pcp115_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp115_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp115_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp115_od46_s0 :
    OnRect 20705 20710 55980 55996 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp115_alpha 48 1 46
        94 2 96 2) :=
  pcp115_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp115_od46_s0_boxes rfl pcp115_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
