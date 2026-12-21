/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 15 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od36_s0_0 :
    pcp042_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_1 :
    pcp042_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_2 :
    pcp042_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_3 :
    pcp042_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_4 :
    pcp042_odBoxOk 36
      ⟨40, 42, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_5 :
    pcp042_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_6 :
    pcp042_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od36_s0_7 :
    pcp042_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 8, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp042_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 36 48 1 48 1 74 2 pcp042_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od36_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 36
        74 2 48 1) :=
  pcp042_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp042_od36_s0_boxes rfl pcp042_od36_s0_ok

theorem pcp042_od37_s0_0 :
    pcp042_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_1 :
    pcp042_odBoxOk 37
      ⟨77, 78, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_2 :
    pcp042_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_3 :
    pcp042_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_4 :
    pcp042_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_5 :
    pcp042_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_6 :
    pcp042_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_7 :
    pcp042_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_8 :
    pcp042_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_9 :
    pcp042_odBoxOk 37
      ⟨91, 95, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od37_s0_10 :
    pcp042_odBoxOk 37
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨77, 78, 2, 10, 7, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 8, 0, false⟩, ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 95, 2, 3, 3, 1, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp042_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 37 48 1 96 2 76 2 pcp042_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od37_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 37
        76 2 96 2) :=
  pcp042_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp042_od37_s0_boxes rfl pcp042_od37_s0_ok

theorem pcp042_od38_s0_0 :
    pcp042_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od38_s0_1 :
    pcp042_odBoxOk 38
      ⟨79, 80, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od38_s0_2 :
    pcp042_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od38_s0_3 :
    pcp042_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od38_s0_4 :
    pcp042_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od38_s0_5 :
    pcp042_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od38_s0_6 :
    pcp042_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 0, true⟩, ⟨79, 80, 2, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp042_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 38 48 1 48 1 78 2 pcp042_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od38_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 38
        78 2 48 1) :=
  pcp042_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp042_od38_s0_boxes rfl pcp042_od38_s0_ok

theorem pcp042_od39_s0_0 :
    pcp042_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_1 :
    pcp042_odBoxOk 39
      ⟨81, 82, 2, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_2 :
    pcp042_odBoxOk 39
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_3 :
    pcp042_odBoxOk 39
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_4 :
    pcp042_odBoxOk 39
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_5 :
    pcp042_odBoxOk 39
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_6 :
    pcp042_odBoxOk 39
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_7 :
    pcp042_odBoxOk 39
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od39_s0_8 :
    pcp042_odBoxOk 39
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp042_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨81, 82, 2, 8, 6, 1, false⟩, ⟨41, 42, 1, 7, 7, 1, false⟩,
   ⟨42, 43, 1, 6, 6, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp042_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 39 48 1 48 1 80 2 pcp042_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od39_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 39
        80 2 48 1) :=
  pcp042_oddSeg 39 80 2 (by decide) 48 1 (by decide)
    pcp042_od39_s0_boxes rfl pcp042_od39_s0_ok

theorem pcp042_od40_s0_0 :
    pcp042_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od40_s0_1 :
    pcp042_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od40_s0_2 :
    pcp042_odBoxOk 40
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od40_s0_3 :
    pcp042_odBoxOk 40
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od40_s0_4 :
    pcp042_odBoxOk 40
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od40_s0_5 :
    pcp042_odBoxOk 40
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp042_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 40 48 1 96 2 82 2 pcp042_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od40_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 40
        82 2 96 2) :=
  pcp042_oddSeg 40 82 2 (by decide) 96 2 (by decide)
    pcp042_od40_s0_boxes rfl pcp042_od40_s0_ok

theorem pcp042_od41_s0_0 :
    pcp042_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od41_s0_1 :
    pcp042_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od41_s0_2 :
    pcp042_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od41_s0_3 :
    pcp042_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od41_s0_4 :
    pcp042_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od41_s0_5 :
    pcp042_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od41_s0_6 :
    pcp042_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp042_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp042_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 41 48 1 48 1 84 2 pcp042_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od41_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 41
        84 2 48 1) :=
  pcp042_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp042_od41_s0_boxes rfl pcp042_od41_s0_ok

theorem pcp042_od42_s0_0 :
    pcp042_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od42_s0_1 :
    pcp042_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od42_s0_2 :
    pcp042_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od42_s0_3 :
    pcp042_odBoxOk 42
      ⟨45, 47, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od42_s0_4 :
    pcp042_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 47, 1, 3, 3, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp042_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 42 48 1 48 1 86 2 pcp042_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od42_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 42
        86 2 48 1) :=
  pcp042_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp042_od42_s0_boxes rfl pcp042_od42_s0_ok

theorem pcp042_od43_s0_0 :
    pcp042_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od43_s0_1 :
    pcp042_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od43_s0_2 :
    pcp042_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od43_s0_3 :
    pcp042_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od43_s0_4 :
    pcp042_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp042_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 43 48 1 48 1 88 2 pcp042_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od43_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 43
        88 2 48 1) :=
  pcp042_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp042_od43_s0_boxes rfl pcp042_od43_s0_ok

theorem pcp042_od44_s0_0 :
    pcp042_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od44_s0_1 :
    pcp042_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od44_s0_2 :
    pcp042_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od44_s0_3 :
    pcp042_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp042_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 44 48 1 48 1 90 2 pcp042_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od44_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 44
        90 2 48 1) :=
  pcp042_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp042_od44_s0_boxes rfl pcp042_od44_s0_ok

theorem pcp042_od45_s0_0 :
    pcp042_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od45_s0_1 :
    pcp042_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od45_s0_2 :
    pcp042_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp042_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 45 48 1 48 1 92 2 pcp042_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od45_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 45
        92 2 48 1) :=
  pcp042_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp042_od45_s0_boxes rfl pcp042_od45_s0_ok

theorem pcp042_od46_s0_0 :
    pcp042_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od46_s0_1 :
    pcp042_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp042_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp042_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 46 48 1 96 2 94 2 pcp042_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od46_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 46
        94 2 96 2) :=
  pcp042_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp042_od46_s0_boxes rfl pcp042_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
