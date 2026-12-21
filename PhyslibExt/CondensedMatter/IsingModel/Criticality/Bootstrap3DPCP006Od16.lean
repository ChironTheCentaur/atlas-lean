/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 16 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od35_s0_0 :
    pcp006_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_1 :
    pcp006_odBoxOk 35
      ⟨73, 74, 2, 12, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_2 :
    pcp006_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_3 :
    pcp006_odBoxOk 35
      ⟨75, 77, 2, 11, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_4 :
    pcp006_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_5 :
    pcp006_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_6 :
    pcp006_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_7 :
    pcp006_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_8 :
    pcp006_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_9 :
    pcp006_odBoxOk 35
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_10 :
    pcp006_odBoxOk 35
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od35_s0_11 :
    pcp006_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 0, true⟩, ⟨73, 74, 2, 12, 10, 1, false⟩, ⟨74, 75, 2, 11, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 10, 0, false⟩, ⟨77, 79, 2, 10, 7, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩,
   ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 1, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp006_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 35 48 1 192 4 72 2 pcp006_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od35_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od35_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 35
        72 2 192 4) :=
  pcp006_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp006_od35_s0_boxes rfl pcp006_od35_s0_ok

theorem pcp006_od36_s0_0 :
    pcp006_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_1 :
    pcp006_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_2 :
    pcp006_odBoxOk 36
      ⟨76, 77, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_3 :
    pcp006_odBoxOk 36
      ⟨77, 79, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_4 :
    pcp006_odBoxOk 36
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_5 :
    pcp006_odBoxOk 36
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_6 :
    pcp006_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_7 :
    pcp006_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_8 :
    pcp006_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_9 :
    pcp006_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_10 :
    pcp006_odBoxOk 36
      ⟨91, 95, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od36_s0_11 :
    pcp006_odBoxOk 36
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 1, true⟩, ⟨75, 76, 2, 11, 7, 1, false⟩, ⟨76, 77, 2, 10, 7, 0, false⟩,
   ⟨77, 79, 2, 10, 7, 1, false⟩, ⟨79, 81, 2, 9, 8, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 95, 2, 3, 3, 1, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp006_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 36 48 1 96 2 74 2 pcp006_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od36_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od36_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 36
        74 2 96 2) :=
  pcp006_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp006_od36_s0_boxes rfl pcp006_od36_s0_ok

theorem pcp006_od37_s0_0 :
    pcp006_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_1 :
    pcp006_odBoxOk 37
      ⟨77, 78, 2, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_2 :
    pcp006_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_3 :
    pcp006_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_4 :
    pcp006_odBoxOk 37
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_5 :
    pcp006_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_6 :
    pcp006_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_7 :
    pcp006_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_8 :
    pcp006_odBoxOk 37
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od37_s0_9 :
    pcp006_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 0, true⟩, ⟨77, 78, 2, 10, 9, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 8, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 93, 2, 4, 4, 1, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp006_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 37 48 1 96 2 76 2 pcp006_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od37_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od37_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 37
        76 2 96 2) :=
  pcp006_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp006_od37_s0_boxes rfl pcp006_od37_s0_ok

theorem pcp006_od38_s0_0 :
    pcp006_odBoxOk 38
      ⟨78, 79, 2, 9, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_1 :
    pcp006_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_2 :
    pcp006_odBoxOk 38
      ⟨80, 81, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_3 :
    pcp006_odBoxOk 38
      ⟨81, 83, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_4 :
    pcp006_odBoxOk 38
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_5 :
    pcp006_odBoxOk 38
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_6 :
    pcp006_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_7 :
    pcp006_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_8 :
    pcp006_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od38_s0_9 :
    pcp006_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 9, 0, true⟩, ⟨79, 80, 2, 9, 7, 1, false⟩, ⟨80, 81, 2, 8, 7, 0, false⟩,
   ⟨81, 83, 2, 8, 7, 1, false⟩, ⟨83, 85, 2, 7, 7, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp006_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 38 48 1 96 2 78 2 pcp006_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od38_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od38_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 38
        78 2 96 2) :=
  pcp006_oddSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp006_od38_s0_boxes rfl pcp006_od38_s0_ok

theorem pcp006_od39_s0_0 :
    pcp006_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_1 :
    pcp006_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_2 :
    pcp006_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_3 :
    pcp006_odBoxOk 39
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_4 :
    pcp006_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_5 :
    pcp006_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_6 :
    pcp006_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_7 :
    pcp006_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od39_s0_8 :
    pcp006_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 7, 0, true⟩, ⟨81, 82, 2, 8, 8, 1, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp006_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 39 48 1 96 2 80 2 pcp006_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od39_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 39
        80 2 96 2) :=
  pcp006_oddSeg 39 80 2 (by decide) 96 2 (by decide)
    pcp006_od39_s0_boxes rfl pcp006_od39_s0_ok

theorem pcp006_od40_s0_0 :
    pcp006_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_1 :
    pcp006_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_2 :
    pcp006_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_3 :
    pcp006_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_4 :
    pcp006_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_5 :
    pcp006_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_6 :
    pcp006_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od40_s0_7 :
    pcp006_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨42, 43, 1, 6, 6, 1, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp006_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 40 48 1 48 1 82 2 pcp006_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od40_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od40_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 40
        82 2 48 1) :=
  pcp006_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp006_od40_s0_boxes rfl pcp006_od40_s0_ok

theorem pcp006_od41_s0_0 :
    pcp006_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od41_s0_1 :
    pcp006_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od41_s0_2 :
    pcp006_odBoxOk 41
      ⟨43, 44, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od41_s0_3 :
    pcp006_odBoxOk 41
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od41_s0_4 :
    pcp006_odBoxOk 41
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od41_s0_5 :
    pcp006_odBoxOk 41
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od41_s0_6 :
    pcp006_odBoxOk 41
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨43, 44, 1, 5, 5, 1, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp006_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 41 48 1 48 1 84 2 pcp006_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od41_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 41
        84 2 48 1) :=
  pcp006_oddSeg 41 84 2 (by decide) 48 1 (by decide)
    pcp006_od41_s0_boxes rfl pcp006_od41_s0_ok

theorem pcp006_od42_s0_0 :
    pcp006_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od42_s0_1 :
    pcp006_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od42_s0_2 :
    pcp006_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od42_s0_3 :
    pcp006_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od42_s0_4 :
    pcp006_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od42_s0_5 :
    pcp006_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨44, 45, 1, 4, 4, 1, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp006_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 42 48 1 48 1 86 2 pcp006_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od42_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 42
        86 2 48 1) :=
  pcp006_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp006_od42_s0_boxes rfl pcp006_od42_s0_ok

theorem pcp006_od43_s0_0 :
    pcp006_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od43_s0_1 :
    pcp006_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od43_s0_2 :
    pcp006_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od43_s0_3 :
    pcp006_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od43_s0_4 :
    pcp006_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp006_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 43 48 1 48 1 88 2 pcp006_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od43_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 43
        88 2 48 1) :=
  pcp006_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp006_od43_s0_boxes rfl pcp006_od43_s0_ok

theorem pcp006_od44_s0_0 :
    pcp006_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od44_s0_1 :
    pcp006_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od44_s0_2 :
    pcp006_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od44_s0_3 :
    pcp006_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp006_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 44 48 1 48 1 90 2 pcp006_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od44_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 44
        90 2 48 1) :=
  pcp006_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp006_od44_s0_boxes rfl pcp006_od44_s0_ok

theorem pcp006_od45_s0_0 :
    pcp006_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od45_s0_1 :
    pcp006_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od45_s0_2 :
    pcp006_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp006_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 45 48 1 48 1 92 2 pcp006_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od45_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 45
        92 2 48 1) :=
  pcp006_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp006_od45_s0_boxes rfl pcp006_od45_s0_ok

theorem pcp006_od46_s0_0 :
    pcp006_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od46_s0_1 :
    pcp006_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp006_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp006_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 46 48 1 96 2 94 2 pcp006_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od46_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 46
        94 2 96 2) :=
  pcp006_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp006_od46_s0_boxes rfl pcp006_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
