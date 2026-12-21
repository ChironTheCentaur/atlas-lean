/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP018Core

/-!
# Parent Odd Continuum Chunk 17 for `[517/1000,324/625]x[2113/1600,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp018_od29_s0_0 :
    pcp018_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_1 :
    pcp018_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_2 :
    pcp018_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_3 :
    pcp018_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_4 :
    pcp018_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_5 :
    pcp018_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_6 :
    pcp018_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_7 :
    pcp018_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_8 :
    pcp018_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_9 :
    pcp018_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_10 :
    pcp018_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_11 :
    pcp018_odBoxOk 29
      ⟨147, 151, 4, 12, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_12 :
    pcp018_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_13 :
    pcp018_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_14 :
    pcp018_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_15 :
    pcp018_odBoxOk 29
      ⟨163, 171, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_16 :
    pcp018_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_17 :
    pcp018_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od29_s0_18 :
    pcp018_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 8, 3, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 133, 4, 16, 6, 1, false⟩, ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 6, 1, false⟩, ⟨147, 151, 4, 12, 9, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 171, 4, 8, 7, 1, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp018_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 29 48 1 384 8 60 2 pcp018_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od29_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od29_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 29
        60 2 384 8) :=
  pcp018_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp018_od29_s0_boxes rfl pcp018_od29_s0_ok

theorem pcp018_od30_s0_0 :
    pcp018_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_1 :
    pcp018_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_2 :
    pcp018_odBoxOk 30
      ⟨64, 65, 2, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_3 :
    pcp018_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_4 :
    pcp018_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_5 :
    pcp018_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_6 :
    pcp018_odBoxOk 30
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_7 :
    pcp018_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_8 :
    pcp018_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_9 :
    pcp018_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_10 :
    pcp018_odBoxOk 30
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_11 :
    pcp018_odBoxOk 30
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_12 :
    pcp018_odBoxOk 30
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_13 :
    pcp018_odBoxOk 30
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_14 :
    pcp018_odBoxOk 30
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_15 :
    pcp018_odBoxOk 30
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od30_s0_16 :
    pcp018_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨64, 65, 2, 16, 5, 1, false⟩,
   ⟨65, 67, 2, 16, 7, 1, false⟩, ⟨67, 69, 2, 15, 6, 1, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩,
   ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 1, false⟩,
   ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp018_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 30 48 1 192 4 62 2 pcp018_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od30_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od30_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 30
        62 2 192 4) :=
  pcp018_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp018_od30_s0_boxes rfl pcp018_od30_s0_ok

theorem pcp018_od31_s0_0 :
    pcp018_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_1 :
    pcp018_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_2 :
    pcp018_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_3 :
    pcp018_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_4 :
    pcp018_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_5 :
    pcp018_odBoxOk 31
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_6 :
    pcp018_odBoxOk 31
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_7 :
    pcp018_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_8 :
    pcp018_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_9 :
    pcp018_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_10 :
    pcp018_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_11 :
    pcp018_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_12 :
    pcp018_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_13 :
    pcp018_odBoxOk 31
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_14 :
    pcp018_odBoxOk 31
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od31_s0_15 :
    pcp018_odBoxOk 31
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 0, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 6, 1, false⟩, ⟨137, 141, 4, 14, 8, 1, false⟩,
   ⟨141, 145, 4, 13, 8, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩, ⟨149, 153, 4, 11, 6, 1, false⟩,
   ⟨153, 157, 4, 10, 6, 1, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 177, 4, 6, 6, 1, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩,
   ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp018_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 31 48 1 384 8 64 2 pcp018_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od31_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od31_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 31
        64 2 384 8) :=
  pcp018_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp018_od31_s0_boxes rfl pcp018_od31_s0_ok

theorem pcp018_od32_s0_0 :
    pcp018_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_1 :
    pcp018_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_2 :
    pcp018_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_3 :
    pcp018_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_4 :
    pcp018_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_5 :
    pcp018_odBoxOk 32
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_6 :
    pcp018_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_7 :
    pcp018_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_8 :
    pcp018_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_9 :
    pcp018_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_10 :
    pcp018_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_11 :
    pcp018_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_12 :
    pcp018_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od32_s0_13 :
    pcp018_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 9, 1, false⟩,
   ⟨35, 36, 1, 13, 6, 1, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp018_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 32 48 1 96 2 66 2 pcp018_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od32_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 32
        66 2 96 2) :=
  pcp018_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp018_od32_s0_boxes rfl pcp018_od32_s0_ok

theorem pcp018_od33_s0_0 :
    pcp018_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_1 :
    pcp018_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_2 :
    pcp018_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_3 :
    pcp018_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_4 :
    pcp018_odBoxOk 33
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_5 :
    pcp018_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_6 :
    pcp018_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_7 :
    pcp018_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_8 :
    pcp018_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_9 :
    pcp018_odBoxOk 33
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_10 :
    pcp018_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_11 :
    pcp018_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_12 :
    pcp018_odBoxOk 33
      ⟨175, 183, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od33_s0_13 :
    pcp018_odBoxOk 33
      ⟨183, 192, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
def pcp018_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 0, true⟩, ⟨138, 139, 4, 14, 5, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 6, 1, false⟩, ⟨143, 147, 4, 13, 8, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩, ⟨159, 163, 4, 9, 6, 1, false⟩,
   ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 1, false⟩, ⟨183, 192, 4, 3, 3, 1, false⟩]
theorem pcp018_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 33 48 1 192 4 68 2 pcp018_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od33_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od33_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 33
        68 2 192 4) :=
  pcp018_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp018_od33_s0_boxes rfl pcp018_od33_s0_ok

theorem pcp018_od34_s0_0 :
    pcp018_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_1 :
    pcp018_odBoxOk 34
      ⟨71, 72, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_2 :
    pcp018_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_3 :
    pcp018_odBoxOk 34
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_4 :
    pcp018_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_5 :
    pcp018_odBoxOk 34
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_6 :
    pcp018_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_7 :
    pcp018_odBoxOk 34
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_8 :
    pcp018_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_9 :
    pcp018_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_10 :
    pcp018_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od34_s0_11 :
    pcp018_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 4, true⟩, ⟨71, 72, 2, 13, 6, 1, false⟩, ⟨36, 37, 1, 12, 8, 1, false⟩,
   ⟨37, 38, 1, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 6, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp018_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 34 48 1 96 2 70 2 pcp018_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od34_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od34_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 34
        70 2 96 2) :=
  pcp018_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp018_od34_s0_boxes rfl pcp018_od34_s0_ok

theorem pcp018_od35_s0_0 :
    pcp018_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_1 :
    pcp018_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_2 :
    pcp018_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_3 :
    pcp018_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_4 :
    pcp018_odBoxOk 35
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_5 :
    pcp018_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_6 :
    pcp018_odBoxOk 35
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_7 :
    pcp018_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_8 :
    pcp018_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_9 :
    pcp018_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_10 :
    pcp018_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_11 :
    pcp018_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_12 :
    pcp018_odBoxOk 35
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od35_s0_13 :
    pcp018_odBoxOk 35
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp018_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 7, 0, true⟩, ⟨146, 147, 4, 12, 5, 1, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩,
   ⟨149, 151, 4, 11, 6, 1, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 191, 4, 3, 3, 1, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp018_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 35 48 1 192 4 72 2 pcp018_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od35_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 35
        72 2 192 4) :=
  pcp018_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp018_od35_s0_boxes rfl pcp018_od35_s0_ok

theorem pcp018_od36_s0_0 :
    pcp018_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_1 :
    pcp018_odBoxOk 36
      ⟨75, 76, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_2 :
    pcp018_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_3 :
    pcp018_odBoxOk 36
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_4 :
    pcp018_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_5 :
    pcp018_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_6 :
    pcp018_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_7 :
    pcp018_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_8 :
    pcp018_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od36_s0_9 :
    pcp018_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp018_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨75, 76, 2, 11, 6, 1, false⟩, ⟨38, 39, 1, 10, 7, 1, false⟩,
   ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp018_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 36 48 1 96 2 74 2 pcp018_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od36_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od36_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 36
        74 2 96 2) :=
  pcp018_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp018_od36_s0_boxes rfl pcp018_od36_s0_ok

theorem pcp018_od37_s0_0 :
    pcp018_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_1 :
    pcp018_odBoxOk 37
      ⟨154, 155, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_2 :
    pcp018_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_3 :
    pcp018_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_4 :
    pcp018_odBoxOk 37
      ⟨161, 165, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_5 :
    pcp018_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_6 :
    pcp018_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_7 :
    pcp018_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_8 :
    pcp018_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_9 :
    pcp018_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp018_od37_s0_10 :
    pcp018_odBoxOk 37
      ⟨185, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp018_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 7, 0, true⟩, ⟨154, 155, 4, 10, 8, 0, false⟩, ⟨155, 157, 4, 10, 6, 1, false⟩,
   ⟨157, 161, 4, 9, 8, 1, false⟩, ⟨161, 165, 4, 8, 7, 1, false⟩, ⟨165, 169, 4, 7, 6, 1, false⟩,
   ⟨169, 173, 4, 6, 6, 1, false⟩, ⟨173, 177, 4, 5, 5, 1, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 1, false⟩]
theorem pcp018_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp018_pPos pcp018_pNeg pcp018_pPosCol pcp018_pNegCol
      20680 20736 52825 53200 40000 37 48 1 192 4 76 2 pcp018_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp018_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp018_od37_s0 :
    OnRect 20680 20736 52825 53200 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp018_alpha 48 1 37
        76 2 192 4) :=
  pcp018_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp018_od37_s0_boxes rfl pcp018_od37_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
