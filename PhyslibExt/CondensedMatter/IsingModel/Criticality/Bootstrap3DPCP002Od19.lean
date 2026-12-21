/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 19 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od38_s0_0 :
    pcp002_odBoxOk 38
      ⟨78, 79, 2, 9, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_1 :
    pcp002_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_2 :
    pcp002_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_3 :
    pcp002_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_4 :
    pcp002_odBoxOk 38
      ⟨82, 83, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_5 :
    pcp002_odBoxOk 38
      ⟨83, 84, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_6 :
    pcp002_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_7 :
    pcp002_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_8 :
    pcp002_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_9 :
    pcp002_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_10 :
    pcp002_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od38_s0_11 :
    pcp002_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp002_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 9, 1, true⟩, ⟨79, 80, 2, 9, 9, 1, false⟩, ⟨80, 81, 2, 8, 6, 1, false⟩,
   ⟨81, 82, 2, 8, 6, 1, false⟩, ⟨82, 83, 2, 7, 6, 1, false⟩, ⟨83, 84, 2, 7, 6, 1, false⟩,
   ⟨42, 43, 1, 6, 6, 1, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp002_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 38 48 1 48 1 78 2 pcp002_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od38_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od38_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 38
        78 2 48 1) :=
  pcp002_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp002_od38_s0_boxes rfl pcp002_od38_s0_ok

theorem pcp002_od39_s0_0 :
    pcp002_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_1 :
    pcp002_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_2 :
    pcp002_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_3 :
    pcp002_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_4 :
    pcp002_odBoxOk 39
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_5 :
    pcp002_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_6 :
    pcp002_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_7 :
    pcp002_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_8 :
    pcp002_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od39_s0_9 :
    pcp002_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 1, true⟩, ⟨162, 163, 4, 8, 6, 1, false⟩, ⟨163, 165, 4, 8, 7, 1, false⟩,
   ⟨165, 167, 4, 7, 6, 1, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 39 48 1 192 4 80 2 pcp002_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od39_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 39
        80 2 192 4) :=
  pcp002_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp002_od39_s0_boxes rfl pcp002_od39_s0_ok

theorem pcp002_od40_s0_0 :
    pcp002_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_1 :
    pcp002_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_2 :
    pcp002_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_3 :
    pcp002_odBoxOk 40
      ⟨85, 86, 2, 6, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_4 :
    pcp002_odBoxOk 40
      ⟨86, 87, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_5 :
    pcp002_odBoxOk 40
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_6 :
    pcp002_odBoxOk 40
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_7 :
    pcp002_odBoxOk 40
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_8 :
    pcp002_odBoxOk 40
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od40_s0_9 :
    pcp002_odBoxOk 40
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp002_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 1, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨84, 85, 2, 6, 6, 1, false⟩,
   ⟨85, 86, 2, 6, 5, 1, false⟩, ⟨86, 87, 2, 5, 5, 1, false⟩, ⟨87, 89, 2, 5, 5, 1, false⟩,
   ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp002_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 40 48 1 192 4 82 2 pcp002_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od40_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od40_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 40
        82 2 192 4) :=
  pcp002_oddSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp002_od40_s0_boxes rfl pcp002_od40_s0_ok

theorem pcp002_od41_s0_0 :
    pcp002_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_1 :
    pcp002_odBoxOk 41
      ⟨170, 171, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_2 :
    pcp002_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_3 :
    pcp002_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_4 :
    pcp002_odBoxOk 41
      ⟨175, 179, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_5 :
    pcp002_odBoxOk 41
      ⟨179, 183, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_6 :
    pcp002_odBoxOk 41
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od41_s0_7 :
    pcp002_odBoxOk 41
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 1, true⟩, ⟨170, 171, 4, 6, 6, 1, false⟩, ⟨171, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 175, 4, 5, 5, 1, false⟩, ⟨175, 179, 4, 5, 5, 1, false⟩, ⟨179, 183, 4, 4, 4, 1, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 41 48 1 192 4 84 2 pcp002_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od41_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 41
        84 2 192 4) :=
  pcp002_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp002_od41_s0_boxes rfl pcp002_od41_s0_ok

theorem pcp002_od42_s0_0 :
    pcp002_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_1 :
    pcp002_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_2 :
    pcp002_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_3 :
    pcp002_odBoxOk 42
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_4 :
    pcp002_odBoxOk 42
      ⟨90, 91, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_5 :
    pcp002_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_6 :
    pcp002_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od42_s0_7 :
    pcp002_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp002_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 1, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 1, false⟩,
   ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 1, false⟩, ⟨91, 93, 2, 3, 3, 1, false⟩,
   ⟨186, 189, 4, 2, 2, 1, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp002_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 42 48 1 192 4 86 2 pcp002_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od42_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od42_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 42
        86 2 192 4) :=
  pcp002_oddSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp002_od42_s0_boxes rfl pcp002_od42_s0_ok

theorem pcp002_od43_s0_0 :
    pcp002_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od43_s0_1 :
    pcp002_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od43_s0_2 :
    pcp002_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od43_s0_3 :
    pcp002_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od43_s0_4 :
    pcp002_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od43_s0_5 :
    pcp002_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp002_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 1, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 1, false⟩,
   ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp002_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 43 48 1 192 4 88 2 pcp002_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od43_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 43
        88 2 192 4) :=
  pcp002_oddSeg 43 88 2 (by decide) 192 4 (by decide)
    pcp002_od43_s0_boxes rfl pcp002_od43_s0_ok

theorem pcp002_od44_s0_0 :
    pcp002_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od44_s0_1 :
    pcp002_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od44_s0_2 :
    pcp002_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od44_s0_3 :
    pcp002_odBoxOk 44
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od44_s0_4 :
    pcp002_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp002_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 1, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨92, 93, 2, 2, 2, 1, false⟩,
   ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp002_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 44 48 1 48 1 90 2 pcp002_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od44_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od44_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od44_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 44
        90 2 48 1) :=
  pcp002_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp002_od44_s0_boxes rfl pcp002_od44_s0_ok

theorem pcp002_od45_s0_0 :
    pcp002_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od45_s0_1 :
    pcp002_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od45_s0_2 :
    pcp002_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp002_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 1, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp002_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 45 48 1 48 1 92 2 pcp002_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od45_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 45
        92 2 48 1) :=
  pcp002_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp002_od45_s0_boxes rfl pcp002_od45_s0_ok

theorem pcp002_od46_s0_0 :
    pcp002_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od46_s0_1 :
    pcp002_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp002_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 1, true⟩, ⟨95, 96, 2, 1, 1, 1, false⟩]
theorem pcp002_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 46 48 1 96 2 94 2 pcp002_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od46_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 46
        94 2 96 2) :=
  pcp002_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp002_od46_s0_boxes rfl pcp002_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
