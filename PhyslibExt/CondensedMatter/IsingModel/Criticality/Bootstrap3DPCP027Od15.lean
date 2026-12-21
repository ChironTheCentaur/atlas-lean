/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP027Core

/-!
# Parent Odd Continuum Chunk 15 for `[1027/2000,103/200]x[2199/1600,69/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp027_od25_s0_0 :
    pcp027_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_1 :
    pcp027_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_2 :
    pcp027_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_3 :
    pcp027_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_4 :
    pcp027_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_5 :
    pcp027_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_6 :
    pcp027_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_7 :
    pcp027_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_8 :
    pcp027_odBoxOk 25
      ⟨119, 123, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_9 :
    pcp027_odBoxOk 25
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_10 :
    pcp027_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_11 :
    pcp027_odBoxOk 25
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_12 :
    pcp027_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_13 :
    pcp027_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_14 :
    pcp027_odBoxOk 25
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_15 :
    pcp027_odBoxOk 25
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_16 :
    pcp027_odBoxOk 25
      ⟨151, 159, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_17 :
    pcp027_odBoxOk 25
      ⟨159, 167, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_18 :
    pcp027_odBoxOk 25
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_19 :
    pcp027_odBoxOk 25
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od25_s0_20 :
    pcp027_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp027_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 3, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 123, 4, 19, 8, 1, false⟩,
   ⟨123, 127, 4, 18, 7, 1, false⟩, ⟨127, 131, 4, 17, 6, 1, false⟩, ⟨131, 135, 4, 16, 7, 0, false⟩,
   ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 159, 4, 11, 8, 0, false⟩, ⟨159, 167, 4, 9, 6, 0, false⟩,
   ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp027_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 25 48 1 192 4 52 2 pcp027_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od25_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od25_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 25
        52 2 192 4) :=
  pcp027_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp027_od25_s0_boxes rfl pcp027_od25_s0_ok

theorem pcp027_od26_s0_0 :
    pcp027_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_1 :
    pcp027_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_2 :
    pcp027_odBoxOk 26
      ⟨56, 57, 2, 20, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_3 :
    pcp027_odBoxOk 26
      ⟨57, 59, 2, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_4 :
    pcp027_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_5 :
    pcp027_odBoxOk 26
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_6 :
    pcp027_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_7 :
    pcp027_odBoxOk 26
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_8 :
    pcp027_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_9 :
    pcp027_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_10 :
    pcp027_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_11 :
    pcp027_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_12 :
    pcp027_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_13 :
    pcp027_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_14 :
    pcp027_odBoxOk 26
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_15 :
    pcp027_odBoxOk 26
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_16 :
    pcp027_odBoxOk 26
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_17 :
    pcp027_odBoxOk 26
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_18 :
    pcp027_odBoxOk 26
      ⟨87, 89, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_19 :
    pcp027_odBoxOk 26
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od26_s0_20 :
    pcp027_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 9, 0, false⟩,
   ⟨57, 59, 2, 20, 9, 1, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩, ⟨61, 63, 2, 18, 7, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 4, 0, false⟩, ⟨89, 93, 2, 4, 4, 1, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp027_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 26 48 1 96 2 54 2 pcp027_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od26_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od26_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 26
        54 2 96 2) :=
  pcp027_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp027_od26_s0_boxes rfl pcp027_od26_s0_ok

theorem pcp027_od27_s0_0 :
    pcp027_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_1 :
    pcp027_odBoxOk 27
      ⟨57, 58, 2, 20, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_2 :
    pcp027_odBoxOk 27
      ⟨58, 59, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_3 :
    pcp027_odBoxOk 27
      ⟨59, 60, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_4 :
    pcp027_odBoxOk 27
      ⟨30, 31, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_5 :
    pcp027_odBoxOk 27
      ⟨31, 32, 1, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_6 :
    pcp027_odBoxOk 27
      ⟨32, 33, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_7 :
    pcp027_odBoxOk 27
      ⟨33, 34, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_8 :
    pcp027_odBoxOk 27
      ⟨34, 35, 1, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_9 :
    pcp027_odBoxOk 27
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_10 :
    pcp027_odBoxOk 27
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_11 :
    pcp027_odBoxOk 27
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_12 :
    pcp027_odBoxOk 27
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_13 :
    pcp027_odBoxOk 27
      ⟨39, 41, 1, 9, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_14 :
    pcp027_odBoxOk 27
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_15 :
    pcp027_odBoxOk 27
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_16 :
    pcp027_odBoxOk 27
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od27_s0_17 :
    pcp027_odBoxOk 27
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 8, 0, true⟩, ⟨57, 58, 2, 20, 10, 1, false⟩, ⟨58, 59, 2, 19, 6, 1, false⟩,
   ⟨59, 60, 2, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 8, 1, false⟩, ⟨31, 32, 1, 17, 8, 1, false⟩,
   ⟨32, 33, 1, 16, 7, 1, false⟩, ⟨33, 34, 1, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 8, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 9, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp027_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 27 48 1 96 2 56 2 pcp027_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od27_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od27_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 27
        56 2 96 2) :=
  pcp027_oddSeg 27 56 2 (by decide) 96 2 (by decide)
    pcp027_od27_s0_boxes rfl pcp027_od27_s0_ok

theorem pcp027_od28_s0_0 :
    pcp027_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_1 :
    pcp027_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_2 :
    pcp027_odBoxOk 28
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_3 :
    pcp027_odBoxOk 28
      ⟨61, 63, 2, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_4 :
    pcp027_odBoxOk 28
      ⟨63, 65, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_5 :
    pcp027_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_6 :
    pcp027_odBoxOk 28
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_7 :
    pcp027_odBoxOk 28
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_8 :
    pcp027_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_9 :
    pcp027_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_10 :
    pcp027_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_11 :
    pcp027_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_12 :
    pcp027_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_13 :
    pcp027_odBoxOk 28
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_14 :
    pcp027_odBoxOk 28
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_15 :
    pcp027_odBoxOk 28
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_16 :
    pcp027_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_17 :
    pcp027_odBoxOk 28
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od28_s0_18 :
    pcp027_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 7, 0, false⟩,
   ⟨61, 63, 2, 18, 7, 1, false⟩, ⟨63, 65, 2, 17, 8, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 6, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 1, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp027_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 28 48 1 192 4 58 2 pcp027_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od28_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od28_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 28
        58 2 192 4) :=
  pcp027_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp027_od28_s0_boxes rfl pcp027_od28_s0_ok

theorem pcp027_od29_s0_0 :
    pcp027_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_1 :
    pcp027_odBoxOk 29
      ⟨61, 62, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_2 :
    pcp027_odBoxOk 29
      ⟨62, 63, 2, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_3 :
    pcp027_odBoxOk 29
      ⟨63, 65, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_4 :
    pcp027_odBoxOk 29
      ⟨65, 67, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_5 :
    pcp027_odBoxOk 29
      ⟨67, 69, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_6 :
    pcp027_odBoxOk 29
      ⟨69, 71, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_7 :
    pcp027_odBoxOk 29
      ⟨71, 73, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_8 :
    pcp027_odBoxOk 29
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_9 :
    pcp027_odBoxOk 29
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_10 :
    pcp027_odBoxOk 29
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_11 :
    pcp027_odBoxOk 29
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_12 :
    pcp027_odBoxOk 29
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_13 :
    pcp027_odBoxOk 29
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_14 :
    pcp027_odBoxOk 29
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od29_s0_15 :
    pcp027_odBoxOk 29
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨61, 62, 2, 18, 8, 1, false⟩, ⟨62, 63, 2, 17, 8, 0, false⟩,
   ⟨63, 65, 2, 17, 8, 1, false⟩, ⟨65, 67, 2, 16, 7, 1, false⟩, ⟨67, 69, 2, 15, 7, 1, false⟩,
   ⟨69, 71, 2, 14, 7, 1, false⟩, ⟨71, 73, 2, 13, 6, 1, false⟩, ⟨73, 75, 2, 12, 7, 0, false⟩,
   ⟨75, 77, 2, 11, 6, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 7, 1, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp027_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 29 48 1 192 4 60 2 pcp027_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od29_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od29_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 29
        60 2 192 4) :=
  pcp027_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp027_od29_s0_boxes rfl pcp027_od29_s0_ok

theorem pcp027_od30_s0_0 :
    pcp027_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_1 :
    pcp027_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_2 :
    pcp027_odBoxOk 30
      ⟨32, 33, 1, 16, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_3 :
    pcp027_odBoxOk 30
      ⟨33, 34, 1, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_4 :
    pcp027_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_5 :
    pcp027_odBoxOk 30
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_6 :
    pcp027_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_7 :
    pcp027_odBoxOk 30
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_8 :
    pcp027_odBoxOk 30
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_9 :
    pcp027_odBoxOk 30
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_10 :
    pcp027_odBoxOk 30
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_11 :
    pcp027_odBoxOk 30
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_12 :
    pcp027_odBoxOk 30
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_13 :
    pcp027_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_14 :
    pcp027_odBoxOk 30
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od30_s0_15 :
    pcp027_odBoxOk 30
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 9, 1, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 10, 1, false⟩,
   ⟨33, 34, 1, 15, 8, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 6, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp027_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 30 48 1 96 2 62 2 pcp027_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od30_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od30_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 30
        62 2 96 2) :=
  pcp027_oddSeg 30 62 2 (by decide) 96 2 (by decide)
    pcp027_od30_s0_boxes rfl pcp027_od30_s0_ok

theorem pcp027_od31_s0_0 :
    pcp027_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_1 :
    pcp027_odBoxOk 31
      ⟨65, 66, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_2 :
    pcp027_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_3 :
    pcp027_odBoxOk 31
      ⟨67, 69, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_4 :
    pcp027_odBoxOk 31
      ⟨69, 71, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_5 :
    pcp027_odBoxOk 31
      ⟨71, 73, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_6 :
    pcp027_odBoxOk 31
      ⟨73, 75, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_7 :
    pcp027_odBoxOk 31
      ⟨75, 77, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_8 :
    pcp027_odBoxOk 31
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_9 :
    pcp027_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_10 :
    pcp027_odBoxOk 31
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_11 :
    pcp027_odBoxOk 31
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_12 :
    pcp027_odBoxOk 31
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_13 :
    pcp027_odBoxOk 31
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od31_s0_14 :
    pcp027_odBoxOk 31
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨65, 66, 2, 16, 8, 1, false⟩, ⟨66, 67, 2, 15, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 7, 1, false⟩, ⟨69, 71, 2, 14, 7, 1, false⟩, ⟨71, 73, 2, 13, 7, 1, false⟩,
   ⟨73, 75, 2, 12, 6, 1, false⟩, ⟨75, 77, 2, 11, 8, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 6, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp027_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 31 48 1 192 4 64 2 pcp027_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od31_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od31_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 31
        64 2 192 4) :=
  pcp027_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp027_od31_s0_boxes rfl pcp027_od31_s0_ok

theorem pcp027_od32_s0_0 :
    pcp027_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_1 :
    pcp027_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_2 :
    pcp027_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_3 :
    pcp027_odBoxOk 32
      ⟨35, 36, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_4 :
    pcp027_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_5 :
    pcp027_odBoxOk 32
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_6 :
    pcp027_odBoxOk 32
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_7 :
    pcp027_odBoxOk 32
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_8 :
    pcp027_odBoxOk 32
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_9 :
    pcp027_odBoxOk 32
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_10 :
    pcp027_odBoxOk 32
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_11 :
    pcp027_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_12 :
    pcp027_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od32_s0_13 :
    pcp027_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 3, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 9, 1, false⟩,
   ⟨35, 36, 1, 13, 7, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 1, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp027_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 32 48 1 96 2 66 2 pcp027_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od32_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od32_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 32
        66 2 96 2) :=
  pcp027_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp027_od32_s0_boxes rfl pcp027_od32_s0_ok

theorem pcp027_od33_s0_0 :
    pcp027_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_1 :
    pcp027_odBoxOk 33
      ⟨69, 70, 2, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_2 :
    pcp027_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_3 :
    pcp027_odBoxOk 33
      ⟨71, 73, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_4 :
    pcp027_odBoxOk 33
      ⟨73, 75, 2, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_5 :
    pcp027_odBoxOk 33
      ⟨75, 77, 2, 11, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_6 :
    pcp027_odBoxOk 33
      ⟨77, 79, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_7 :
    pcp027_odBoxOk 33
      ⟨79, 81, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_8 :
    pcp027_odBoxOk 33
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_9 :
    pcp027_odBoxOk 33
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_10 :
    pcp027_odBoxOk 33
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_11 :
    pcp027_odBoxOk 33
      ⟨87, 91, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_12 :
    pcp027_odBoxOk 33
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp027_od33_s0_13 :
    pcp027_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp027_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 7, 0, true⟩, ⟨69, 70, 2, 14, 7, 1, false⟩, ⟨70, 71, 2, 13, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 7, 1, false⟩, ⟨73, 75, 2, 12, 7, 1, false⟩, ⟨75, 77, 2, 11, 10, 0, false⟩,
   ⟨77, 79, 2, 10, 8, 0, false⟩, ⟨79, 81, 2, 9, 7, 0, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 1, false⟩,
   ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp027_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp027_pPos pcp027_pNeg pcp027_pPosCol pcp027_pNegCol
      4108 4120 10995 11040 8000 33 48 1 192 4 68 2 pcp027_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp027_od33_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp027_od33_s0 :
    OnRect 4108 4120 10995 11040 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp027_alpha 48 1 33
        68 2 192 4) :=
  pcp027_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp027_od33_s0_boxes rfl pcp027_od33_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
