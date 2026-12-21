/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP101Core

/-!
# Parent Odd Continuum Chunk 18 for `[64/125,1027/2000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp101_od38_s0_0 :
    pcp101_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp101_od38_s0_1 :
    pcp101_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od38_s0_2 :
    pcp101_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od38_s0_3 :
    pcp101_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od38_s0_4 :
    pcp101_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od38_s0_5 :
    pcp101_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od38_s0_6 :
    pcp101_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp101_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 3, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp101_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 38 48 1 48 1 78 2 pcp101_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od38_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 38
        78 2 48 1) :=
  pcp101_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp101_od38_s0_boxes rfl pcp101_od38_s0_ok

theorem pcp101_od39_s0_0 :
    pcp101_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_1 :
    pcp101_odBoxOk 39
      ⟨81, 82, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_2 :
    pcp101_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_3 :
    pcp101_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_4 :
    pcp101_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_5 :
    pcp101_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_6 :
    pcp101_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_7 :
    pcp101_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_8 :
    pcp101_odBoxOk 39
      ⟨186, 189, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od39_s0_9 :
    pcp101_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp101_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 6, 1, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 1, false⟩, ⟨85, 87, 2, 6, 6, 1, false⟩, ⟨87, 89, 2, 5, 5, 1, false⟩,
   ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 1, false⟩,
   ⟨189, 192, 4, 1, 1, 1, false⟩]
theorem pcp101_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 39 48 1 192 4 80 2 pcp101_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od39_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 39
        80 2 192 4) :=
  pcp101_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp101_od39_s0_boxes rfl pcp101_od39_s0_ok

theorem pcp101_od40_s0_0 :
    pcp101_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od40_s0_1 :
    pcp101_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od40_s0_2 :
    pcp101_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od40_s0_3 :
    pcp101_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od40_s0_4 :
    pcp101_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od40_s0_5 :
    pcp101_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp101_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp101_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 40 48 1 96 2 82 2 pcp101_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od40_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 40
        82 2 96 2) :=
  pcp101_oddSeg 40 82 2 (by decide) 96 2 (by decide)
    pcp101_od40_s0_boxes rfl pcp101_od40_s0_ok

theorem pcp101_od41_s0_0 :
    pcp101_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od41_s0_1 :
    pcp101_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od41_s0_2 :
    pcp101_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od41_s0_3 :
    pcp101_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od41_s0_4 :
    pcp101_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od41_s0_5 :
    pcp101_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od41_s0_6 :
    pcp101_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp101_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩,
   ⟨44, 45, 1, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩,
   ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp101_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 41 48 1 48 1 84 2 pcp101_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od41_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 41
        84 2 48 1) :=
  pcp101_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp101_od41_s0_boxes rfl pcp101_od41_s0_ok

theorem pcp101_od42_s0_0 :
    pcp101_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od42_s0_1 :
    pcp101_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od42_s0_2 :
    pcp101_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od42_s0_3 :
    pcp101_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od42_s0_4 :
    pcp101_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp101_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp101_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 42 48 1 48 1 86 2 pcp101_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od42_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 42
        86 2 48 1) :=
  pcp101_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp101_od42_s0_boxes rfl pcp101_od42_s0_ok

theorem pcp101_od43_s0_0 :
    pcp101_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od43_s0_1 :
    pcp101_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od43_s0_2 :
    pcp101_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od43_s0_3 :
    pcp101_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od43_s0_4 :
    pcp101_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp101_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp101_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 43 48 1 48 1 88 2 pcp101_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od43_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 43
        88 2 48 1) :=
  pcp101_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp101_od43_s0_boxes rfl pcp101_od43_s0_ok

theorem pcp101_od44_s0_0 :
    pcp101_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od44_s0_1 :
    pcp101_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od44_s0_2 :
    pcp101_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp101_od44_s0_3 :
    pcp101_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp101_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp101_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 44 48 1 48 1 90 2 pcp101_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od44_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 44
        90 2 48 1) :=
  pcp101_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp101_od44_s0_boxes rfl pcp101_od44_s0_ok

theorem pcp101_od45_s0_0 :
    pcp101_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od45_s0_1 :
    pcp101_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp101_od45_s0_2 :
    pcp101_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp101_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp101_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 45 48 1 48 1 92 2 pcp101_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od45_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 45
        92 2 48 1) :=
  pcp101_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp101_od45_s0_boxes rfl pcp101_od45_s0_ok

theorem pcp101_od46_s0_0 :
    pcp101_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp101_od46_s0_1 :
    pcp101_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp101_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp101_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp101_pPos pcp101_pNeg pcp101_pPosCol pcp101_pNegCol
      1024 1027 2640 2660 2000 46 48 1 96 2 94 2 pcp101_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp101_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp101_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp101_od46_s0 :
    OnRect 1024 1027 2640 2660 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp101_alpha 48 1 46
        94 2 96 2) :=
  pcp101_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp101_od46_s0_boxes rfl pcp101_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
