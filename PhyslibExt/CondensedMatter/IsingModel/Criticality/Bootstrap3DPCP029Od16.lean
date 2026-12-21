/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 16 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od23_s0_0 :
    pcp029_odBoxOk 23
      ⟨48, 49, 2, 24, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_1 :
    pcp029_odBoxOk 23
      ⟨98, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_2 :
    pcp029_odBoxOk 23
      ⟨99, 101, 4, 24, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_3 :
    pcp029_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_4 :
    pcp029_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_5 :
    pcp029_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_6 :
    pcp029_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_7 :
    pcp029_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_8 :
    pcp029_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_9 :
    pcp029_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_10 :
    pcp029_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_11 :
    pcp029_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_12 :
    pcp029_odBoxOk 23
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_13 :
    pcp029_odBoxOk 23
      ⟨121, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_14 :
    pcp029_odBoxOk 23
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_15 :
    pcp029_odBoxOk 23
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_16 :
    pcp029_odBoxOk 23
      ⟨131, 135, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_17 :
    pcp029_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_18 :
    pcp029_odBoxOk 23
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_19 :
    pcp029_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_20 :
    pcp029_odBoxOk 23
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_21 :
    pcp029_odBoxOk 23
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_22 :
    pcp029_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_23 :
    pcp029_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_24 :
    pcp029_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_25 :
    pcp029_odBoxOk 23
      ⟨167, 175, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_26 :
    pcp029_odBoxOk 23
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od23_s0_27 :
    pcp029_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp029_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 7, 1, true⟩, ⟨98, 99, 4, 24, 6, 1, false⟩, ⟨99, 101, 4, 24, 10, 1, false⟩,
   ⟨101, 103, 4, 23, 7, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩,
   ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 5, 1, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩,
   ⟨127, 131, 4, 17, 7, 1, false⟩, ⟨131, 135, 4, 16, 6, 1, false⟩, ⟨135, 139, 4, 15, 6, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 175, 4, 7, 6, 1, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp029_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 23 48 1 192 4 48 2 pcp029_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od23_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od23_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 23
        48 2 192 4) :=
  pcp029_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp029_od23_s0_boxes rfl pcp029_od23_s0_ok

theorem pcp029_od24_s0_0 :
    pcp029_odBoxOk 24
      ⟨100, 101, 4, 23, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_1 :
    pcp029_odBoxOk 24
      ⟨101, 103, 4, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_2 :
    pcp029_odBoxOk 24
      ⟨103, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_3 :
    pcp029_odBoxOk 24
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_4 :
    pcp029_odBoxOk 24
      ⟨107, 109, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_5 :
    pcp029_odBoxOk 24
      ⟨109, 111, 4, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_6 :
    pcp029_odBoxOk 24
      ⟨111, 115, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_7 :
    pcp029_odBoxOk 24
      ⟨115, 119, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_8 :
    pcp029_odBoxOk 24
      ⟨119, 123, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_9 :
    pcp029_odBoxOk 24
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_10 :
    pcp029_odBoxOk 24
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_11 :
    pcp029_odBoxOk 24
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_12 :
    pcp029_odBoxOk 24
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_13 :
    pcp029_odBoxOk 24
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_14 :
    pcp029_odBoxOk 24
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_15 :
    pcp029_odBoxOk 24
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_16 :
    pcp029_odBoxOk 24
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_17 :
    pcp029_odBoxOk 24
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_18 :
    pcp029_odBoxOk 24
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_19 :
    pcp029_odBoxOk 24
      ⟨163, 171, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_20 :
    pcp029_odBoxOk 24
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_21 :
    pcp029_odBoxOk 24
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od24_s0_22 :
    pcp029_odBoxOk 24
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od24_s0_boxes : List OddFastBox :=
  [⟨100, 101, 4, 23, 7, 1, true⟩, ⟨101, 103, 4, 23, 7, 4, true⟩, ⟨103, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 5, 1, false⟩, ⟨109, 111, 4, 21, 5, 1, false⟩,
   ⟨111, 115, 4, 21, 9, 1, false⟩, ⟨115, 119, 4, 20, 6, 1, false⟩, ⟨119, 123, 4, 19, 7, 0, false⟩,
   ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 5, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 147, 4, 13, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩,
   ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 171, 4, 8, 7, 1, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp029_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 24 48 1 384 8 100 4 pcp029_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od24_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od24_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 24
        100 4 384 8) :=
  pcp029_oddSeg 24 100 4 (by decide) 384 8 (by decide)
    pcp029_od24_s0_boxes rfl pcp029_od24_s0_ok

theorem pcp029_od25_s0_0 :
    pcp029_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_1 :
    pcp029_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_2 :
    pcp029_odBoxOk 25
      ⟨107, 109, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_3 :
    pcp029_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_4 :
    pcp029_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_5 :
    pcp029_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_6 :
    pcp029_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_7 :
    pcp029_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_8 :
    pcp029_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_9 :
    pcp029_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_10 :
    pcp029_odBoxOk 25
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_11 :
    pcp029_odBoxOk 25
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_12 :
    pcp029_odBoxOk 25
      ⟨127, 131, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_13 :
    pcp029_odBoxOk 25
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_14 :
    pcp029_odBoxOk 25
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_15 :
    pcp029_odBoxOk 25
      ⟨139, 143, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_16 :
    pcp029_odBoxOk 25
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_17 :
    pcp029_odBoxOk 25
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_18 :
    pcp029_odBoxOk 25
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_19 :
    pcp029_odBoxOk 25
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_20 :
    pcp029_odBoxOk 25
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_21 :
    pcp029_odBoxOk 25
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_22 :
    pcp029_odBoxOk 25
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_23 :
    pcp029_odBoxOk 25
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_24 :
    pcp029_odBoxOk 25
      ⟨175, 183, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od25_s0_25 :
    pcp029_odBoxOk 25
      ⟨183, 192, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
def pcp029_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 8, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩,
   ⟨127, 131, 4, 17, 8, 1, false⟩, ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩,
   ⟨139, 143, 4, 14, 6, 1, false⟩, ⟨143, 147, 4, 13, 6, 1, false⟩, ⟨147, 151, 4, 12, 7, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 5, 1, false⟩, ⟨183, 192, 4, 3, 3, 1, false⟩]
theorem pcp029_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 25 48 1 192 4 52 2 pcp029_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od25_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od25_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 25
        52 2 192 4) :=
  pcp029_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp029_od25_s0_boxes rfl pcp029_od25_s0_ok

theorem pcp029_od26_s0_0 :
    pcp029_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_1 :
    pcp029_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_2 :
    pcp029_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_3 :
    pcp029_odBoxOk 26
      ⟨57, 58, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_4 :
    pcp029_odBoxOk 26
      ⟨58, 59, 2, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_5 :
    pcp029_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_6 :
    pcp029_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_7 :
    pcp029_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_8 :
    pcp029_odBoxOk 26
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_9 :
    pcp029_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_10 :
    pcp029_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_11 :
    pcp029_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_12 :
    pcp029_odBoxOk 26
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_13 :
    pcp029_odBoxOk 26
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_14 :
    pcp029_odBoxOk 26
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_15 :
    pcp029_odBoxOk 26
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_16 :
    pcp029_odBoxOk 26
      ⟨81, 85, 2, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_17 :
    pcp029_odBoxOk 26
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_18 :
    pcp029_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od26_s0_19 :
    pcp029_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp029_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 9, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 58, 2, 20, 5, 1, false⟩, ⟨58, 59, 2, 19, 5, 1, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩,
   ⟨61, 63, 2, 18, 6, 1, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 85, 2, 8, 7, 1, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp029_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 26 48 1 192 4 54 2 pcp029_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od26_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od26_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 26
        54 2 192 4) :=
  pcp029_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp029_od26_s0_boxes rfl pcp029_od26_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
