/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP042Core

/-!
# Parent Odd Continuum Chunk 14 for `[2057/4000,103/200]x[4281/3200,4311/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp042_od25_s0_0 :
    pcp042_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_1 :
    pcp042_odBoxOk 25
      ⟨106, 107, 4, 22, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_2 :
    pcp042_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_3 :
    pcp042_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_4 :
    pcp042_odBoxOk 25
      ⟨111, 115, 4, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_5 :
    pcp042_odBoxOk 25
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_6 :
    pcp042_odBoxOk 25
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_7 :
    pcp042_odBoxOk 25
      ⟨123, 127, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_8 :
    pcp042_odBoxOk 25
      ⟨127, 131, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_9 :
    pcp042_odBoxOk 25
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_10 :
    pcp042_odBoxOk 25
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_11 :
    pcp042_odBoxOk 25
      ⟨139, 147, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_12 :
    pcp042_odBoxOk 25
      ⟨147, 155, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_13 :
    pcp042_odBoxOk 25
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_14 :
    pcp042_odBoxOk 25
      ⟨163, 171, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_15 :
    pcp042_odBoxOk 25
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od25_s0_16 :
    pcp042_odBoxOk 25
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp042_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 8, 0, true⟩, ⟨106, 107, 4, 22, 4, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 115, 4, 21, 8, 1, false⟩, ⟨115, 119, 4, 20, 7, 1, false⟩,
   ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 6, 1, false⟩, ⟨127, 131, 4, 17, 6, 1, false⟩,
   ⟨131, 135, 4, 16, 7, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 147, 4, 14, 7, 1, false⟩,
   ⟨147, 155, 4, 12, 6, 0, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 5, 0, false⟩,
   ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp042_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 25 48 1 192 4 52 2 pcp042_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od25_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od25_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 25
        52 2 192 4) :=
  pcp042_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp042_od25_s0_boxes rfl pcp042_od25_s0_ok

theorem pcp042_od26_s0_0 :
    pcp042_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_1 :
    pcp042_odBoxOk 26
      ⟨55, 56, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_2 :
    pcp042_odBoxOk 26
      ⟨28, 29, 1, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_3 :
    pcp042_odBoxOk 26
      ⟨29, 30, 1, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_4 :
    pcp042_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_5 :
    pcp042_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_6 :
    pcp042_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_7 :
    pcp042_odBoxOk 26
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_8 :
    pcp042_odBoxOk 26
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_9 :
    pcp042_odBoxOk 26
      ⟨35, 37, 1, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_10 :
    pcp042_odBoxOk 26
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_11 :
    pcp042_odBoxOk 26
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_12 :
    pcp042_odBoxOk 26
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_13 :
    pcp042_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_14 :
    pcp042_odBoxOk 26
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od26_s0_15 :
    pcp042_odBoxOk 26
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 6, 1, false⟩, ⟨28, 29, 1, 20, 9, 1, false⟩,
   ⟨29, 30, 1, 19, 8, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩,
   ⟨35, 37, 1, 13, 7, 1, false⟩, ⟨37, 39, 1, 11, 7, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp042_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 26 48 1 96 2 54 2 pcp042_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od26_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 26
        54 2 96 2) :=
  pcp042_oddSeg 26 54 2 (by decide) 96 2 (by decide)
    pcp042_od26_s0_boxes rfl pcp042_od26_s0_ok

theorem pcp042_od27_s0_0 :
    pcp042_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_1 :
    pcp042_odBoxOk 27
      ⟨114, 115, 4, 20, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_2 :
    pcp042_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_3 :
    pcp042_odBoxOk 27
      ⟨117, 119, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_4 :
    pcp042_odBoxOk 27
      ⟨119, 123, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_5 :
    pcp042_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_6 :
    pcp042_odBoxOk 27
      ⟨127, 131, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_7 :
    pcp042_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_8 :
    pcp042_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_9 :
    pcp042_odBoxOk 27
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_10 :
    pcp042_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_11 :
    pcp042_odBoxOk 27
      ⟨147, 155, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_12 :
    pcp042_odBoxOk 27
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_13 :
    pcp042_odBoxOk 27
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_14 :
    pcp042_odBoxOk 27
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od27_s0_15 :
    pcp042_odBoxOk 27
      ⟨179, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp042_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨114, 115, 4, 20, 4, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 5, 1, false⟩, ⟨119, 123, 4, 19, 7, 1, false⟩, ⟨123, 127, 4, 18, 7, 1, false⟩,
   ⟨127, 131, 4, 17, 6, 1, false⟩, ⟨131, 135, 4, 16, 6, 1, false⟩, ⟨135, 139, 4, 15, 6, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 155, 4, 12, 7, 1, false⟩,
   ⟨155, 163, 4, 10, 6, 0, false⟩, ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩,
   ⟨179, 192, 4, 4, 4, 0, false⟩]
theorem pcp042_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 27 48 1 192 4 56 2 pcp042_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od27_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od27_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 27
        56 2 192 4) :=
  pcp042_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp042_od27_s0_boxes rfl pcp042_od27_s0_ok

theorem pcp042_od28_s0_0 :
    pcp042_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_1 :
    pcp042_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_2 :
    pcp042_odBoxOk 28
      ⟨30, 31, 1, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_3 :
    pcp042_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_4 :
    pcp042_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_5 :
    pcp042_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_6 :
    pcp042_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_7 :
    pcp042_odBoxOk 28
      ⟨35, 37, 1, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_8 :
    pcp042_odBoxOk 28
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_9 :
    pcp042_odBoxOk 28
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_10 :
    pcp042_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_11 :
    pcp042_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_12 :
    pcp042_odBoxOk 28
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od28_s0_13 :
    pcp042_odBoxOk 28
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 7, 1, false⟩,
   ⟨31, 32, 1, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 8, 1, false⟩, ⟨37, 39, 1, 11, 7, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp042_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 28 48 1 96 2 58 2 pcp042_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od28_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 28
        58 2 96 2) :=
  pcp042_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp042_od28_s0_boxes rfl pcp042_od28_s0_ok

theorem pcp042_od29_s0_0 :
    pcp042_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_1 :
    pcp042_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_2 :
    pcp042_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_3 :
    pcp042_odBoxOk 29
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_4 :
    pcp042_odBoxOk 29
      ⟨129, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_5 :
    pcp042_odBoxOk 29
      ⟨133, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_6 :
    pcp042_odBoxOk 29
      ⟨137, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_7 :
    pcp042_odBoxOk 29
      ⟨141, 145, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_8 :
    pcp042_odBoxOk 29
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_9 :
    pcp042_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_10 :
    pcp042_odBoxOk 29
      ⟨153, 161, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_11 :
    pcp042_odBoxOk 29
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_12 :
    pcp042_odBoxOk 29
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_13 :
    pcp042_odBoxOk 29
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od29_s0_14 :
    pcp042_odBoxOk 29
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨122, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 129, 4, 17, 8, 1, false⟩, ⟨129, 133, 4, 16, 6, 1, false⟩, ⟨133, 137, 4, 15, 6, 1, false⟩,
   ⟨137, 141, 4, 14, 6, 1, false⟩, ⟨141, 145, 4, 13, 6, 1, false⟩, ⟨145, 149, 4, 12, 8, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 161, 4, 10, 8, 1, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩,
   ⟨169, 177, 4, 6, 6, 0, false⟩, ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp042_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 29 48 1 384 8 60 2 pcp042_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od29_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od29_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 29
        60 2 384 8) :=
  pcp042_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp042_od29_s0_boxes rfl pcp042_od29_s0_ok

theorem pcp042_od30_s0_0 :
    pcp042_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_1 :
    pcp042_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_2 :
    pcp042_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_3 :
    pcp042_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_4 :
    pcp042_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_5 :
    pcp042_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_6 :
    pcp042_odBoxOk 30
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_7 :
    pcp042_odBoxOk 30
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_8 :
    pcp042_odBoxOk 30
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_9 :
    pcp042_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_10 :
    pcp042_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od30_s0_11 :
    pcp042_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 9, 1, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 7, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 7, 1, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp042_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 30 48 1 48 1 62 2 pcp042_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od30_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od30_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 30
        62 2 48 1) :=
  pcp042_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp042_od30_s0_boxes rfl pcp042_od30_s0_ok

theorem pcp042_od31_s0_0 :
    pcp042_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_1 :
    pcp042_odBoxOk 31
      ⟨65, 66, 2, 16, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_2 :
    pcp042_odBoxOk 31
      ⟨66, 67, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_3 :
    pcp042_odBoxOk 31
      ⟨67, 69, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_4 :
    pcp042_odBoxOk 31
      ⟨69, 71, 2, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_5 :
    pcp042_odBoxOk 31
      ⟨71, 73, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_6 :
    pcp042_odBoxOk 31
      ⟨73, 75, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_7 :
    pcp042_odBoxOk 31
      ⟨75, 77, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_8 :
    pcp042_odBoxOk 31
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_9 :
    pcp042_odBoxOk 31
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_10 :
    pcp042_odBoxOk 31
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_11 :
    pcp042_odBoxOk 31
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_12 :
    pcp042_odBoxOk 31
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od31_s0_13 :
    pcp042_odBoxOk 31
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨65, 66, 2, 16, 9, 1, false⟩, ⟨66, 67, 2, 15, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 7, 1, false⟩, ⟨69, 71, 2, 14, 6, 1, false⟩, ⟨71, 73, 2, 13, 6, 1, false⟩,
   ⟨73, 75, 2, 12, 6, 1, false⟩, ⟨75, 77, 2, 11, 6, 1, false⟩, ⟨77, 79, 2, 10, 7, 0, false⟩,
   ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 85, 2, 8, 7, 1, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp042_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 31 48 1 192 4 64 2 pcp042_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od31_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od31_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 31
        64 2 192 4) :=
  pcp042_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp042_od31_s0_boxes rfl pcp042_od31_s0_ok

theorem pcp042_od32_s0_0 :
    pcp042_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_1 :
    pcp042_odBoxOk 32
      ⟨67, 68, 2, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_2 :
    pcp042_odBoxOk 32
      ⟨34, 35, 1, 14, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_3 :
    pcp042_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_4 :
    pcp042_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_5 :
    pcp042_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_6 :
    pcp042_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_7 :
    pcp042_odBoxOk 32
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_8 :
    pcp042_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_9 :
    pcp042_odBoxOk 32
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od32_s0_10 :
    pcp042_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 3, true⟩, ⟨67, 68, 2, 15, 5, 1, false⟩, ⟨34, 35, 1, 14, 11, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 8, 1, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp042_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 32 48 1 96 2 66 2 pcp042_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od32_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od32_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 32
        66 2 96 2) :=
  pcp042_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp042_od32_s0_boxes rfl pcp042_od32_s0_ok

theorem pcp042_od33_s0_0 :
    pcp042_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_1 :
    pcp042_odBoxOk 33
      ⟨69, 70, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_2 :
    pcp042_odBoxOk 33
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_3 :
    pcp042_odBoxOk 33
      ⟨71, 73, 2, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_4 :
    pcp042_odBoxOk 33
      ⟨73, 75, 2, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_5 :
    pcp042_odBoxOk 33
      ⟨75, 77, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_6 :
    pcp042_odBoxOk 33
      ⟨77, 79, 2, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_7 :
    pcp042_odBoxOk 33
      ⟨79, 81, 2, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_8 :
    pcp042_odBoxOk 33
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_9 :
    pcp042_odBoxOk 33
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_10 :
    pcp042_odBoxOk 33
      ⟨85, 89, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_11 :
    pcp042_odBoxOk 33
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od33_s0_12 :
    pcp042_odBoxOk 33
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨69, 70, 2, 14, 8, 1, false⟩, ⟨70, 71, 2, 13, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 6, 1, false⟩, ⟨73, 75, 2, 12, 6, 1, false⟩, ⟨75, 77, 2, 11, 6, 1, false⟩,
   ⟨77, 79, 2, 10, 6, 1, false⟩, ⟨79, 81, 2, 9, 6, 1, false⟩, ⟨81, 83, 2, 8, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 89, 2, 6, 6, 1, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp042_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 33 48 1 192 4 68 2 pcp042_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od33_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od33_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 33
        68 2 192 4) :=
  pcp042_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp042_od33_s0_boxes rfl pcp042_od33_s0_ok

theorem pcp042_od34_s0_0 :
    pcp042_odBoxOk 34
      ⟨70, 71, 2, 13, 10, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_1 :
    pcp042_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_2 :
    pcp042_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_3 :
    pcp042_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_4 :
    pcp042_odBoxOk 34
      ⟨38, 40, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_5 :
    pcp042_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_6 :
    pcp042_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_7 :
    pcp042_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od34_s0_8 :
    pcp042_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 10, 0, true⟩, ⟨71, 72, 2, 13, 7, 0, false⟩, ⟨36, 37, 1, 12, 8, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 9, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp042_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 34 48 1 48 1 70 2 pcp042_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od34_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 34
        70 2 48 1) :=
  pcp042_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp042_od34_s0_boxes rfl pcp042_od34_s0_ok

theorem pcp042_od35_s0_0 :
    pcp042_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_1 :
    pcp042_odBoxOk 35
      ⟨73, 74, 2, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_2 :
    pcp042_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_3 :
    pcp042_odBoxOk 35
      ⟨75, 77, 2, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_4 :
    pcp042_odBoxOk 35
      ⟨77, 79, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_5 :
    pcp042_odBoxOk 35
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_6 :
    pcp042_odBoxOk 35
      ⟨81, 83, 2, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_7 :
    pcp042_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_8 :
    pcp042_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_9 :
    pcp042_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_10 :
    pcp042_odBoxOk 35
      ⟨89, 93, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp042_od35_s0_11 :
    pcp042_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp042_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨73, 74, 2, 12, 8, 1, false⟩, ⟨74, 75, 2, 11, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 6, 1, false⟩, ⟨77, 79, 2, 10, 8, 0, false⟩, ⟨79, 81, 2, 9, 8, 0, false⟩,
   ⟨81, 83, 2, 8, 8, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 93, 2, 4, 4, 1, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp042_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp042_pPos pcp042_pNeg pcp042_pPosCol pcp042_pNegCol
      8228 8240 21405 21555 16000 35 48 1 96 2 72 2 pcp042_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp042_od35_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp042_od35_s0 :
    OnRect 8228 8240 21405 21555 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp042_alpha 48 1 35
        72 2 96 2) :=
  pcp042_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp042_od35_s0_boxes rfl pcp042_od35_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
