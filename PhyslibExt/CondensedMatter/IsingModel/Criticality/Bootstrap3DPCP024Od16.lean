/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Odd Continuum Chunk 16 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_od39_s0_0 :
    pcp024_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_1 :
    pcp024_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_2 :
    pcp024_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_3 :
    pcp024_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_4 :
    pcp024_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_5 :
    pcp024_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_6 :
    pcp024_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_7 :
    pcp024_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od39_s0_8 :
    pcp024_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 7, 0, true⟩, ⟨81, 82, 2, 8, 8, 1, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 7, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp024_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 39 48 1 96 2 80 2 pcp024_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od39_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 39
        80 2 96 2) :=
  pcp024_oddSeg 39 80 2 (by decide) 96 2 (by decide)
    pcp024_od39_s0_boxes rfl pcp024_od39_s0_ok

theorem pcp024_od40_s0_0 :
    pcp024_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_1 :
    pcp024_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_2 :
    pcp024_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_3 :
    pcp024_odBoxOk 40
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_4 :
    pcp024_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_5 :
    pcp024_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_6 :
    pcp024_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_7 :
    pcp024_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od40_s0_8 :
    pcp024_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨84, 85, 2, 6, 6, 0, false⟩,
   ⟨85, 86, 2, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp024_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 40 48 1 48 1 82 2 pcp024_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od40_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od40_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 40
        82 2 48 1) :=
  pcp024_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp024_od40_s0_boxes rfl pcp024_od40_s0_ok

theorem pcp024_od41_s0_0 :
    pcp024_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od41_s0_1 :
    pcp024_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od41_s0_2 :
    pcp024_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od41_s0_3 :
    pcp024_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od41_s0_4 :
    pcp024_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od41_s0_5 :
    pcp024_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od41_s0_6 :
    pcp024_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp024_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 41 48 1 96 2 84 2 pcp024_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od41_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 41
        84 2 96 2) :=
  pcp024_oddSeg 41 84 2 (by decide) 96 2 (by decide)
    pcp024_od41_s0_boxes rfl pcp024_od41_s0_ok

theorem pcp024_od42_s0_0 :
    pcp024_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od42_s0_1 :
    pcp024_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od42_s0_2 :
    pcp024_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od42_s0_3 :
    pcp024_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od42_s0_4 :
    pcp024_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od42_s0_5 :
    pcp024_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od42_s0_6 :
    pcp024_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp024_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 42 48 1 192 4 86 2 pcp024_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od42_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od42_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 42
        86 2 192 4) :=
  pcp024_oddSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp024_od42_s0_boxes rfl pcp024_od42_s0_ok

theorem pcp024_od43_s0_0 :
    pcp024_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od43_s0_1 :
    pcp024_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od43_s0_2 :
    pcp024_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od43_s0_3 :
    pcp024_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od43_s0_4 :
    pcp024_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp024_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 43 48 1 48 1 88 2 pcp024_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od43_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 43
        88 2 48 1) :=
  pcp024_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp024_od43_s0_boxes rfl pcp024_od43_s0_ok

theorem pcp024_od44_s0_0 :
    pcp024_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od44_s0_1 :
    pcp024_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od44_s0_2 :
    pcp024_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od44_s0_3 :
    pcp024_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od44_s0_4 :
    pcp024_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨92, 93, 2, 2, 2, 0, false⟩,
   ⟨93, 95, 2, 2, 2, 1, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp024_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 44 48 1 96 2 90 2 pcp024_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od44_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od44_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od44_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 44
        90 2 96 2) :=
  pcp024_oddSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp024_od44_s0_boxes rfl pcp024_od44_s0_ok

theorem pcp024_od45_s0_0 :
    pcp024_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od45_s0_1 :
    pcp024_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od45_s0_2 :
    pcp024_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp024_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 45 48 1 48 1 92 2 pcp024_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od45_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 45
        92 2 48 1) :=
  pcp024_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp024_od45_s0_boxes rfl pcp024_od45_s0_ok

theorem pcp024_od46_s0_0 :
    pcp024_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od46_s0_1 :
    pcp024_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp024_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 46 48 1 96 2 94 2 pcp024_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od46_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 46
        94 2 96 2) :=
  pcp024_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp024_od46_s0_boxes rfl pcp024_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
