/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 16 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od32_s0_0 :
    pcp000_odBoxOk 32
      ⟨66, 67, 2, 15, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_1 :
    pcp000_odBoxOk 32
      ⟨67, 68, 2, 15, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_2 :
    pcp000_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_3 :
    pcp000_odBoxOk 32
      ⟨69, 70, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_4 :
    pcp000_odBoxOk 32
      ⟨70, 71, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_5 :
    pcp000_odBoxOk 32
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_6 :
    pcp000_odBoxOk 32
      ⟨36, 37, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_7 :
    pcp000_odBoxOk 32
      ⟨37, 38, 1, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_8 :
    pcp000_odBoxOk 32
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_9 :
    pcp000_odBoxOk 32
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_10 :
    pcp000_odBoxOk 32
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_11 :
    pcp000_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_12 :
    pcp000_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_13 :
    pcp000_odBoxOk 32
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_14 :
    pcp000_odBoxOk 32
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_15 :
    pcp000_odBoxOk 32
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od32_s0_16 :
    pcp000_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp000_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 9, 1, true⟩, ⟨67, 68, 2, 15, 9, 1, false⟩, ⟨68, 69, 2, 14, 6, 1, false⟩,
   ⟨69, 70, 2, 14, 6, 1, false⟩, ⟨70, 71, 2, 13, 8, 0, false⟩, ⟨71, 72, 2, 13, 7, 0, false⟩,
   ⟨36, 37, 1, 12, 9, 1, false⟩, ⟨37, 38, 1, 11, 7, 1, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 1, false⟩]
theorem pcp000_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 32 48 1 48 1 66 2 pcp000_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od32_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od32_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 32
        66 2 48 1) :=
  pcp000_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp000_od32_s0_boxes rfl pcp000_od32_s0_ok

theorem pcp000_od33_s0_0 :
    pcp000_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_1 :
    pcp000_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_2 :
    pcp000_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_3 :
    pcp000_odBoxOk 33
      ⟨141, 145, 4, 13, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_4 :
    pcp000_odBoxOk 33
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_5 :
    pcp000_odBoxOk 33
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_6 :
    pcp000_odBoxOk 33
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_7 :
    pcp000_odBoxOk 33
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_8 :
    pcp000_odBoxOk 33
      ⟨161, 169, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_9 :
    pcp000_odBoxOk 33
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_10 :
    pcp000_odBoxOk 33
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od33_s0_11 :
    pcp000_odBoxOk 33
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 7, 1, true⟩, ⟨138, 139, 4, 14, 6, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 145, 4, 13, 10, 1, false⟩, ⟨145, 149, 4, 12, 8, 0, false⟩,
   ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 169, 4, 8, 8, 1, false⟩, ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp000_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 33 48 1 384 8 68 2 pcp000_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od33_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od33_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 33
        68 2 384 8) :=
  pcp000_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp000_od33_s0_boxes rfl pcp000_od33_s0_ok

theorem pcp000_od34_s0_0 :
    pcp000_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_1 :
    pcp000_odBoxOk 34
      ⟨71, 72, 2, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_2 :
    pcp000_odBoxOk 34
      ⟨72, 73, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_3 :
    pcp000_odBoxOk 34
      ⟨73, 74, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_4 :
    pcp000_odBoxOk 34
      ⟨74, 75, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_5 :
    pcp000_odBoxOk 34
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_6 :
    pcp000_odBoxOk 34
      ⟨77, 79, 2, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_7 :
    pcp000_odBoxOk 34
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_8 :
    pcp000_odBoxOk 34
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_9 :
    pcp000_odBoxOk 34
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_10 :
    pcp000_odBoxOk 34
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_11 :
    pcp000_odBoxOk 34
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_12 :
    pcp000_odBoxOk 34
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_13 :
    pcp000_odBoxOk 34
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od34_s0_14 :
    pcp000_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 1, true⟩, ⟨71, 72, 2, 13, 9, 1, false⟩, ⟨72, 73, 2, 12, 6, 1, false⟩,
   ⟨73, 74, 2, 12, 6, 1, false⟩, ⟨74, 75, 2, 11, 7, 0, false⟩, ⟨75, 77, 2, 11, 8, 1, false⟩,
   ⟨77, 79, 2, 10, 7, 1, false⟩, ⟨79, 81, 2, 9, 7, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp000_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 34 48 1 96 2 70 2 pcp000_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od34_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od34_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 34
        70 2 96 2) :=
  pcp000_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp000_od34_s0_boxes rfl pcp000_od34_s0_ok

theorem pcp000_od35_s0_0 :
    pcp000_odBoxOk 35
      ⟨72, 73, 2, 12, 9, 3, true⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_1 :
    pcp000_odBoxOk 35
      ⟨73, 74, 2, 12, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_2 :
    pcp000_odBoxOk 35
      ⟨74, 75, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_3 :
    pcp000_odBoxOk 35
      ⟨75, 77, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_4 :
    pcp000_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_5 :
    pcp000_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_6 :
    pcp000_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_7 :
    pcp000_odBoxOk 35
      ⟨83, 87, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_8 :
    pcp000_odBoxOk 35
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od35_s0_9 :
    pcp000_odBoxOk 35
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp000_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 9, 3, true⟩, ⟨73, 74, 2, 12, 10, 1, false⟩, ⟨74, 75, 2, 11, 7, 0, false⟩,
   ⟨75, 77, 2, 11, 8, 1, false⟩, ⟨77, 79, 2, 10, 7, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩,
   ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 87, 2, 7, 7, 1, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp000_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 35 48 1 96 2 72 2 pcp000_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od35_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od35_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 35
        72 2 96 2) :=
  pcp000_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp000_od35_s0_boxes rfl pcp000_od35_s0_ok

theorem pcp000_od36_s0_0 :
    pcp000_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_1 :
    pcp000_odBoxOk 36
      ⟨75, 76, 2, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_2 :
    pcp000_odBoxOk 36
      ⟨76, 77, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_3 :
    pcp000_odBoxOk 36
      ⟨77, 78, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_4 :
    pcp000_odBoxOk 36
      ⟨39, 40, 1, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_5 :
    pcp000_odBoxOk 36
      ⟨40, 41, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_6 :
    pcp000_odBoxOk 36
      ⟨41, 42, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_7 :
    pcp000_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_8 :
    pcp000_odBoxOk 36
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_9 :
    pcp000_odBoxOk 36
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_10 :
    pcp000_odBoxOk 36
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_11 :
    pcp000_odBoxOk 36
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od36_s0_12 :
    pcp000_odBoxOk 36
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp000_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 8, 1, true⟩, ⟨75, 76, 2, 11, 8, 1, false⟩, ⟨76, 77, 2, 10, 6, 1, false⟩,
   ⟨77, 78, 2, 10, 7, 0, false⟩, ⟨39, 40, 1, 9, 8, 1, false⟩, ⟨40, 41, 1, 8, 7, 1, false⟩,
   ⟨41, 42, 1, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp000_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 36 48 1 48 1 74 2 pcp000_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od36_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od36_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 36
        74 2 48 1) :=
  pcp000_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp000_od36_s0_boxes rfl pcp000_od36_s0_ok

theorem pcp000_od37_s0_0 :
    pcp000_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_1 :
    pcp000_odBoxOk 37
      ⟨77, 78, 2, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_2 :
    pcp000_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_3 :
    pcp000_odBoxOk 37
      ⟨79, 81, 2, 9, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_4 :
    pcp000_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_5 :
    pcp000_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_6 :
    pcp000_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_7 :
    pcp000_odBoxOk 37
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_8 :
    pcp000_odBoxOk 37
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od37_s0_9 :
    pcp000_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 0, true⟩, ⟨77, 78, 2, 10, 9, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 9, 0, false⟩, ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp000_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 37 48 1 192 4 76 2 pcp000_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od37_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od37_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 37
        76 2 192 4) :=
  pcp000_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp000_od37_s0_boxes rfl pcp000_od37_s0_ok

theorem pcp000_od38_s0_0 :
    pcp000_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_1 :
    pcp000_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_2 :
    pcp000_odBoxOk 38
      ⟨80, 81, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_3 :
    pcp000_odBoxOk 38
      ⟨81, 83, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_4 :
    pcp000_odBoxOk 38
      ⟨83, 85, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_5 :
    pcp000_odBoxOk 38
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_6 :
    pcp000_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_7 :
    pcp000_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_8 :
    pcp000_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od38_s0_9 :
    pcp000_odBoxOk 38
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 1, true⟩, ⟨79, 80, 2, 9, 7, 1, false⟩, ⟨80, 81, 2, 8, 8, 0, false⟩,
   ⟨81, 83, 2, 8, 8, 1, false⟩, ⟨83, 85, 2, 7, 7, 1, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp000_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 38 48 1 96 2 78 2 pcp000_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od38_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od38_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 38
        78 2 96 2) :=
  pcp000_oddSeg 38 78 2 (by decide) 96 2 (by decide)
    pcp000_od38_s0_boxes rfl pcp000_od38_s0_ok

theorem pcp000_od39_s0_0 :
    pcp000_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_1 :
    pcp000_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_2 :
    pcp000_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_3 :
    pcp000_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_4 :
    pcp000_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_5 :
    pcp000_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_6 :
    pcp000_odBoxOk 39
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od39_s0_7 :
    pcp000_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 0, true⟩, ⟨81, 82, 2, 8, 8, 1, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 7, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 93, 2, 4, 4, 1, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp000_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 39 48 1 96 2 80 2 pcp000_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od39_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od39_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 39
        80 2 96 2) :=
  pcp000_oddSeg 39 80 2 (by decide) 96 2 (by decide)
    pcp000_od39_s0_boxes rfl pcp000_od39_s0_ok

theorem pcp000_od40_s0_0 :
    pcp000_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_1 :
    pcp000_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_2 :
    pcp000_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_3 :
    pcp000_odBoxOk 40
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_4 :
    pcp000_odBoxOk 40
      ⟨87, 89, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_5 :
    pcp000_odBoxOk 40
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_6 :
    pcp000_odBoxOk 40
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_7 :
    pcp000_odBoxOk 40
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od40_s0_8 :
    pcp000_odBoxOk 40
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp000_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 3, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨84, 85, 2, 6, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 1, false⟩, ⟨87, 89, 2, 5, 5, 1, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp000_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 40 48 1 192 4 82 2 pcp000_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od40_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od40_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 40
        82 2 192 4) :=
  pcp000_oddSeg 40 82 2 (by decide) 192 4 (by decide)
    pcp000_od40_s0_boxes rfl pcp000_od40_s0_ok

theorem pcp000_od41_s0_0 :
    pcp000_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od41_s0_1 :
    pcp000_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od41_s0_2 :
    pcp000_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od41_s0_3 :
    pcp000_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od41_s0_4 :
    pcp000_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od41_s0_5 :
    pcp000_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od41_s0_6 :
    pcp000_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp000_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 41 48 1 96 2 84 2 pcp000_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od41_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 41
        84 2 96 2) :=
  pcp000_oddSeg 41 84 2 (by decide) 96 2 (by decide)
    pcp000_od41_s0_boxes rfl pcp000_od41_s0_ok

theorem pcp000_od42_s0_0 :
    pcp000_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od42_s0_1 :
    pcp000_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od42_s0_2 :
    pcp000_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od42_s0_3 :
    pcp000_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od42_s0_4 :
    pcp000_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od42_s0_5 :
    pcp000_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od42_s0_6 :
    pcp000_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp000_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 1, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp000_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 42 48 1 192 4 86 2 pcp000_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od42_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od42_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 42
        86 2 192 4) :=
  pcp000_oddSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp000_od42_s0_boxes rfl pcp000_od42_s0_ok

theorem pcp000_od43_s0_0 :
    pcp000_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od43_s0_1 :
    pcp000_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od43_s0_2 :
    pcp000_odBoxOk 43
      ⟨45, 46, 1, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od43_s0_3 :
    pcp000_odBoxOk 43
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od43_s0_4 :
    pcp000_odBoxOk 43
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp000_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨45, 46, 1, 3, 3, 1, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp000_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 43 48 1 48 1 88 2 pcp000_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od43_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od43_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 43
        88 2 48 1) :=
  pcp000_oddSeg 43 88 2 (by decide) 48 1 (by decide)
    pcp000_od43_s0_boxes rfl pcp000_od43_s0_ok

theorem pcp000_od44_s0_0 :
    pcp000_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od44_s0_1 :
    pcp000_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od44_s0_2 :
    pcp000_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od44_s0_3 :
    pcp000_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp000_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 1, false⟩, ⟨46, 47, 1, 2, 2, 1, false⟩,
   ⟨47, 48, 1, 1, 1, 1, false⟩]
theorem pcp000_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 44 48 1 48 1 90 2 pcp000_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od44_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 44
        90 2 48 1) :=
  pcp000_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp000_od44_s0_boxes rfl pcp000_od44_s0_ok

theorem pcp000_od45_s0_0 :
    pcp000_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od45_s0_1 :
    pcp000_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od45_s0_2 :
    pcp000_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp000_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 1, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp000_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 45 48 1 48 1 92 2 pcp000_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od45_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 45
        92 2 48 1) :=
  pcp000_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp000_od45_s0_boxes rfl pcp000_od45_s0_ok

theorem pcp000_od46_s0_0 :
    pcp000_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp000_od46_s0_1 :
    pcp000_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 1, false⟩ = true := by
  decide +kernel
def pcp000_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 1, false⟩]
theorem pcp000_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 46 48 1 96 2 94 2 pcp000_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od46_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 46
        94 2 96 2) :=
  pcp000_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp000_od46_s0_boxes rfl pcp000_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
