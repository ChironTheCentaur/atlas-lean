/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP006Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,517/1000]x[139/100,557/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp006_od26_s0_0 :
    pcp006_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_1 :
    pcp006_odBoxOk 26
      ⟨55, 56, 2, 21, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_2 :
    pcp006_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_3 :
    pcp006_odBoxOk 26
      ⟨57, 58, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_4 :
    pcp006_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_5 :
    pcp006_odBoxOk 26
      ⟨59, 60, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_6 :
    pcp006_odBoxOk 26
      ⟨30, 31, 1, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_7 :
    pcp006_odBoxOk 26
      ⟨31, 32, 1, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_8 :
    pcp006_odBoxOk 26
      ⟨32, 33, 1, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_9 :
    pcp006_odBoxOk 26
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_10 :
    pcp006_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_11 :
    pcp006_odBoxOk 26
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_12 :
    pcp006_odBoxOk 26
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_13 :
    pcp006_odBoxOk 26
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_14 :
    pcp006_odBoxOk 26
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_15 :
    pcp006_odBoxOk 26
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_16 :
    pcp006_odBoxOk 26
      ⟨40, 42, 1, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_17 :
    pcp006_odBoxOk 26
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_18 :
    pcp006_odBoxOk 26
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od26_s0_19 :
    pcp006_odBoxOk 26
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 11, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 58, 2, 20, 6, 1, false⟩, ⟨58, 59, 2, 19, 5, 1, false⟩, ⟨59, 60, 2, 19, 7, 0, false⟩,
   ⟨30, 31, 1, 18, 9, 1, false⟩, ⟨31, 32, 1, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 7, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 7, 1, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp006_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 26 48 1 48 1 54 2 pcp006_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od26_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od26_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 26
        54 2 48 1) :=
  pcp006_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp006_od26_s0_boxes rfl pcp006_od26_s0_ok

theorem pcp006_od27_s0_0 :
    pcp006_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_1 :
    pcp006_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_2 :
    pcp006_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_3 :
    pcp006_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_4 :
    pcp006_odBoxOk 27
      ⟨119, 123, 4, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_5 :
    pcp006_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_6 :
    pcp006_odBoxOk 27
      ⟨127, 131, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_7 :
    pcp006_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_8 :
    pcp006_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_9 :
    pcp006_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_10 :
    pcp006_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_11 :
    pcp006_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_12 :
    pcp006_odBoxOk 27
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_13 :
    pcp006_odBoxOk 27
      ⟨155, 163, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_14 :
    pcp006_odBoxOk 27
      ⟨163, 171, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_15 :
    pcp006_odBoxOk 27
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_16 :
    pcp006_odBoxOk 27
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od27_s0_17 :
    pcp006_odBoxOk 27
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 8, 1, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 7, 0, false⟩, ⟨119, 123, 4, 19, 9, 1, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 7, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 163, 4, 10, 8, 1, false⟩, ⟨163, 171, 4, 8, 7, 0, false⟩,
   ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp006_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 27 48 1 384 8 56 2 pcp006_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od27_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od27_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 27
        56 2 384 8) :=
  pcp006_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp006_od27_s0_boxes rfl pcp006_od27_s0_ok

theorem pcp006_od28_s0_0 :
    pcp006_odBoxOk 28
      ⟨58, 59, 2, 19, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_1 :
    pcp006_odBoxOk 28
      ⟨59, 60, 2, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_2 :
    pcp006_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_3 :
    pcp006_odBoxOk 28
      ⟨61, 62, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_4 :
    pcp006_odBoxOk 28
      ⟨62, 63, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_5 :
    pcp006_odBoxOk 28
      ⟨63, 65, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_6 :
    pcp006_odBoxOk 28
      ⟨65, 67, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_7 :
    pcp006_odBoxOk 28
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_8 :
    pcp006_odBoxOk 28
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_9 :
    pcp006_odBoxOk 28
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_10 :
    pcp006_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_11 :
    pcp006_odBoxOk 28
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_12 :
    pcp006_odBoxOk 28
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_13 :
    pcp006_odBoxOk 28
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_14 :
    pcp006_odBoxOk 28
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_15 :
    pcp006_odBoxOk 28
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_16 :
    pcp006_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_17 :
    pcp006_odBoxOk 28
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od28_s0_18 :
    pcp006_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 11, 1, true⟩, ⟨59, 60, 2, 19, 9, 1, false⟩, ⟨60, 61, 2, 18, 6, 1, false⟩,
   ⟨61, 62, 2, 18, 6, 1, false⟩, ⟨62, 63, 2, 17, 7, 0, false⟩, ⟨63, 65, 2, 17, 8, 1, false⟩,
   ⟨65, 67, 2, 16, 7, 1, false⟩, ⟨67, 69, 2, 15, 7, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 7, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp006_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 28 48 1 192 4 58 2 pcp006_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od28_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od28_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 28
        58 2 192 4) :=
  pcp006_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp006_od28_s0_boxes rfl pcp006_od28_s0_ok

theorem pcp006_od29_s0_0 :
    pcp006_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_1 :
    pcp006_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_2 :
    pcp006_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_3 :
    pcp006_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_4 :
    pcp006_odBoxOk 29
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_5 :
    pcp006_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_6 :
    pcp006_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_7 :
    pcp006_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_8 :
    pcp006_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_9 :
    pcp006_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_10 :
    pcp006_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_11 :
    pcp006_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_12 :
    pcp006_odBoxOk 29
      ⟨159, 167, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_13 :
    pcp006_odBoxOk 29
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_14 :
    pcp006_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od29_s0_15 :
    pcp006_odBoxOk 29
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 1, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 7, 0, false⟩, ⟨127, 131, 4, 17, 8, 1, false⟩, ⟨131, 135, 4, 16, 8, 0, false⟩,
   ⟨135, 139, 4, 15, 7, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩,
   ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 167, 4, 9, 8, 1, false⟩, ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp006_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 29 48 1 192 4 60 2 pcp006_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od29_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od29_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 29
        60 2 192 4) :=
  pcp006_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp006_od29_s0_boxes rfl pcp006_od29_s0_ok

theorem pcp006_od30_s0_0 :
    pcp006_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_1 :
    pcp006_odBoxOk 30
      ⟨63, 64, 2, 17, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_2 :
    pcp006_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_3 :
    pcp006_odBoxOk 30
      ⟨65, 66, 2, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_4 :
    pcp006_odBoxOk 30
      ⟨33, 34, 1, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_5 :
    pcp006_odBoxOk 30
      ⟨34, 35, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_6 :
    pcp006_odBoxOk 30
      ⟨35, 36, 1, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_7 :
    pcp006_odBoxOk 30
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_8 :
    pcp006_odBoxOk 30
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_9 :
    pcp006_odBoxOk 30
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_10 :
    pcp006_odBoxOk 30
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_11 :
    pcp006_odBoxOk 30
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_12 :
    pcp006_odBoxOk 30
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_13 :
    pcp006_odBoxOk 30
      ⟨42, 44, 1, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_14 :
    pcp006_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od30_s0_15 :
    pcp006_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 9, 1, true⟩, ⟨63, 64, 2, 17, 9, 1, false⟩, ⟨64, 65, 2, 16, 6, 1, false⟩,
   ⟨65, 66, 2, 16, 6, 1, false⟩, ⟨33, 34, 1, 15, 8, 1, false⟩, ⟨34, 35, 1, 14, 7, 1, false⟩,
   ⟨35, 36, 1, 13, 7, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 1, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp006_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 30 48 1 48 1 62 2 pcp006_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od30_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od30_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 30
        62 2 48 1) :=
  pcp006_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp006_od30_s0_boxes rfl pcp006_od30_s0_ok

theorem pcp006_od31_s0_0 :
    pcp006_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_1 :
    pcp006_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_2 :
    pcp006_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_3 :
    pcp006_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_4 :
    pcp006_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_5 :
    pcp006_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_6 :
    pcp006_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_7 :
    pcp006_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_8 :
    pcp006_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_9 :
    pcp006_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_10 :
    pcp006_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_11 :
    pcp006_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_12 :
    pcp006_odBoxOk 31
      ⟨167, 175, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_13 :
    pcp006_odBoxOk 31
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od31_s0_14 :
    pcp006_odBoxOk 31
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp006_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 3, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 0, false⟩,
   ⟨143, 147, 4, 13, 7, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 175, 4, 7, 7, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp006_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 31 48 1 192 4 64 2 pcp006_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od31_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od31_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 31
        64 2 192 4) :=
  pcp006_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp006_od31_s0_boxes rfl pcp006_od31_s0_ok

theorem pcp006_od32_s0_0 :
    pcp006_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_1 :
    pcp006_odBoxOk 32
      ⟨67, 68, 2, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_2 :
    pcp006_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_3 :
    pcp006_odBoxOk 32
      ⟨69, 71, 2, 14, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_4 :
    pcp006_odBoxOk 32
      ⟨71, 73, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_5 :
    pcp006_odBoxOk 32
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_6 :
    pcp006_odBoxOk 32
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_7 :
    pcp006_odBoxOk 32
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_8 :
    pcp006_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_9 :
    pcp006_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_10 :
    pcp006_odBoxOk 32
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_11 :
    pcp006_odBoxOk 32
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_12 :
    pcp006_odBoxOk 32
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_13 :
    pcp006_odBoxOk 32
      ⟨182, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od32_s0_14 :
    pcp006_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 1, true⟩, ⟨67, 68, 2, 15, 8, 1, false⟩, ⟨68, 69, 2, 14, 6, 1, false⟩,
   ⟨69, 71, 2, 14, 10, 1, false⟩, ⟨71, 73, 2, 13, 7, 1, false⟩, ⟨73, 75, 2, 12, 7, 0, false⟩,
   ⟨75, 77, 2, 11, 6, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨182, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp006_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 32 48 1 192 4 66 2 pcp006_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od32_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od32_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 32
        66 2 192 4) :=
  pcp006_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp006_od32_s0_boxes rfl pcp006_od32_s0_ok

theorem pcp006_od33_s0_0 :
    pcp006_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_1 :
    pcp006_odBoxOk 33
      ⟨138, 139, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_2 :
    pcp006_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_3 :
    pcp006_odBoxOk 33
      ⟨141, 145, 4, 13, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_4 :
    pcp006_odBoxOk 33
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_5 :
    pcp006_odBoxOk 33
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_6 :
    pcp006_odBoxOk 33
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_7 :
    pcp006_odBoxOk 33
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_8 :
    pcp006_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_9 :
    pcp006_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_10 :
    pcp006_odBoxOk 33
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_11 :
    pcp006_odBoxOk 33
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od33_s0_12 :
    pcp006_odBoxOk 33
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 0, true⟩, ⟨138, 139, 4, 14, 9, 0, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 145, 4, 13, 10, 1, false⟩, ⟨145, 149, 4, 12, 8, 0, false⟩,
   ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 177, 4, 6, 6, 1, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp006_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 33 48 1 384 8 68 2 pcp006_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od33_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od33_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 33
        68 2 384 8) :=
  pcp006_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp006_od33_s0_boxes rfl pcp006_od33_s0_ok

theorem pcp006_od34_s0_0 :
    pcp006_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_1 :
    pcp006_odBoxOk 34
      ⟨71, 72, 2, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_2 :
    pcp006_odBoxOk 34
      ⟨72, 73, 2, 12, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_3 :
    pcp006_odBoxOk 34
      ⟨73, 75, 2, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_4 :
    pcp006_odBoxOk 34
      ⟨75, 77, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_5 :
    pcp006_odBoxOk 34
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_6 :
    pcp006_odBoxOk 34
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_7 :
    pcp006_odBoxOk 34
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_8 :
    pcp006_odBoxOk 34
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_9 :
    pcp006_odBoxOk 34
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_10 :
    pcp006_odBoxOk 34
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_11 :
    pcp006_odBoxOk 34
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp006_od34_s0_12 :
    pcp006_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp006_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 1, true⟩, ⟨71, 72, 2, 13, 8, 1, false⟩, ⟨72, 73, 2, 12, 11, 0, false⟩,
   ⟨73, 75, 2, 12, 8, 1, false⟩, ⟨75, 77, 2, 11, 7, 1, false⟩, ⟨77, 79, 2, 10, 7, 0, false⟩,
   ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 85, 2, 7, 5, 0, false⟩,
   ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 93, 2, 4, 4, 1, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp006_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp006_pPos pcp006_pNeg pcp006_pPosCol pcp006_pNegCol
      1030 1034 2780 2785 2000 34 48 1 96 2 70 2 pcp006_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp006_od34_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp006_od34_s0 :
    OnRect 1030 1034 2780 2785 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp006_alpha 48 1 34
        70 2 96 2) :=
  pcp006_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp006_od34_s0_boxes rfl pcp006_od34_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
