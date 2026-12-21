/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP074Core

/-!
# Parent Odd Continuum Chunk 13 for `[517/1000,324/625]x[557/400,697/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp074_od23_s0_0 :
    pcp074_odBoxOk 23
      ⟨48, 49, 2, 24, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_1 :
    pcp074_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_2 :
    pcp074_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_3 :
    pcp074_odBoxOk 23
      ⟨101, 103, 4, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_4 :
    pcp074_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_5 :
    pcp074_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_6 :
    pcp074_odBoxOk 23
      ⟨107, 111, 4, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_7 :
    pcp074_odBoxOk 23
      ⟨111, 115, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_8 :
    pcp074_odBoxOk 23
      ⟨115, 119, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_9 :
    pcp074_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_10 :
    pcp074_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_11 :
    pcp074_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_12 :
    pcp074_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_13 :
    pcp074_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_14 :
    pcp074_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_15 :
    pcp074_odBoxOk 23
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_16 :
    pcp074_odBoxOk 23
      ⟨147, 155, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_17 :
    pcp074_odBoxOk 23
      ⟨155, 163, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_18 :
    pcp074_odBoxOk 23
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_19 :
    pcp074_odBoxOk 23
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_20 :
    pcp074_odBoxOk 23
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od23_s0_21 :
    pcp074_odBoxOk 23
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 8, 0, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 7, 0, false⟩, ⟨103, 105, 4, 23, 6, 0, false⟩, ⟨105, 107, 4, 22, 6, 0, false⟩,
   ⟨107, 111, 4, 22, 8, 1, false⟩, ⟨111, 115, 4, 21, 8, 0, false⟩, ⟨115, 119, 4, 20, 6, 0, false⟩,
   ⟨119, 123, 4, 19, 6, 0, false⟩, ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩,
   ⟨131, 135, 4, 16, 5, 0, false⟩, ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 155, 4, 12, 8, 1, false⟩, ⟨155, 163, 4, 10, 6, 0, false⟩,
   ⟨163, 171, 4, 8, 6, 0, false⟩, ⟨171, 179, 4, 6, 5, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp074_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 23 48 1 384 8 48 2 pcp074_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od23_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od23_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 23
        48 2 384 8) :=
  pcp074_oddSeg 23 48 2 (by decide) 384 8 (by decide)
    pcp074_od23_s0_boxes rfl pcp074_od23_s0_ok

theorem pcp074_od24_s0_0 :
    pcp074_odBoxOk 24
      ⟨50, 51, 2, 23, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_1 :
    pcp074_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_2 :
    pcp074_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_3 :
    pcp074_odBoxOk 24
      ⟨53, 55, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_4 :
    pcp074_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_5 :
    pcp074_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_6 :
    pcp074_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_7 :
    pcp074_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_8 :
    pcp074_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_9 :
    pcp074_odBoxOk 24
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_10 :
    pcp074_odBoxOk 24
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_11 :
    pcp074_odBoxOk 24
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_12 :
    pcp074_odBoxOk 24
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_13 :
    pcp074_odBoxOk 24
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_14 :
    pcp074_odBoxOk 24
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_15 :
    pcp074_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_16 :
    pcp074_odBoxOk 24
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od24_s0_17 :
    pcp074_odBoxOk 24
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 10, 1, true⟩, ⟨51, 52, 2, 23, 9, 1, false⟩, ⟨52, 53, 2, 22, 6, 0, false⟩,
   ⟨53, 55, 2, 22, 10, 1, false⟩, ⟨55, 57, 2, 21, 7, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 73, 2, 14, 7, 0, false⟩,
   ⟨73, 77, 2, 12, 6, 0, false⟩, ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp074_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 24 48 1 192 4 50 2 pcp074_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od24_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od24_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 24
        50 2 192 4) :=
  pcp074_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp074_od24_s0_boxes rfl pcp074_od24_s0_ok

theorem pcp074_od25_s0_0 :
    pcp074_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_1 :
    pcp074_odBoxOk 25
      ⟨106, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_2 :
    pcp074_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_3 :
    pcp074_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_4 :
    pcp074_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_5 :
    pcp074_odBoxOk 25
      ⟨113, 117, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_6 :
    pcp074_odBoxOk 25
      ⟨117, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_7 :
    pcp074_odBoxOk 25
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_8 :
    pcp074_odBoxOk 25
      ⟨125, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_9 :
    pcp074_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_10 :
    pcp074_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_11 :
    pcp074_odBoxOk 25
      ⟨137, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_12 :
    pcp074_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_13 :
    pcp074_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_14 :
    pcp074_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_15 :
    pcp074_odBoxOk 25
      ⟨153, 161, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_16 :
    pcp074_odBoxOk 25
      ⟨161, 169, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_17 :
    pcp074_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_18 :
    pcp074_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od25_s0_19 :
    pcp074_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 0, true⟩, ⟨106, 107, 4, 22, 7, 0, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 0, false⟩, ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 8, 1, false⟩,
   ⟨117, 121, 4, 19, 7, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩, ⟨125, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 161, 4, 10, 8, 0, false⟩, ⟨161, 169, 4, 8, 6, 0, false⟩, ⟨169, 177, 4, 6, 6, 0, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp074_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 25 48 1 384 8 52 2 pcp074_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od25_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od25_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 25
        52 2 384 8) :=
  pcp074_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp074_od25_s0_boxes rfl pcp074_od25_s0_ok

theorem pcp074_od26_s0_0 :
    pcp074_odBoxOk 26
      ⟨54, 55, 2, 21, 11, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_1 :
    pcp074_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_2 :
    pcp074_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_3 :
    pcp074_odBoxOk 26
      ⟨57, 59, 2, 20, 14, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_4 :
    pcp074_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_5 :
    pcp074_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_6 :
    pcp074_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_7 :
    pcp074_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_8 :
    pcp074_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_9 :
    pcp074_odBoxOk 26
      ⟨69, 73, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_10 :
    pcp074_odBoxOk 26
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_11 :
    pcp074_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_12 :
    pcp074_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_13 :
    pcp074_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_14 :
    pcp074_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od26_s0_15 :
    pcp074_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 11, 0, true⟩, ⟨55, 56, 2, 21, 8, 1, false⟩, ⟨56, 57, 2, 20, 6, 0, false⟩,
   ⟨57, 59, 2, 20, 14, 0, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 73, 2, 14, 8, 1, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩,
   ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp074_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 26 48 1 192 4 54 2 pcp074_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od26_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 26
        54 2 192 4) :=
  pcp074_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp074_od26_s0_boxes rfl pcp074_od26_s0_ok

theorem pcp074_od27_s0_0 :
    pcp074_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_1 :
    pcp074_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_2 :
    pcp074_odBoxOk 27
      ⟨115, 117, 4, 20, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_3 :
    pcp074_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_4 :
    pcp074_odBoxOk 27
      ⟨119, 123, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_5 :
    pcp074_odBoxOk 27
      ⟨123, 127, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_6 :
    pcp074_odBoxOk 27
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_7 :
    pcp074_odBoxOk 27
      ⟨131, 135, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_8 :
    pcp074_odBoxOk 27
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_9 :
    pcp074_odBoxOk 27
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_10 :
    pcp074_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_11 :
    pcp074_odBoxOk 27
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_12 :
    pcp074_odBoxOk 27
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_13 :
    pcp074_odBoxOk 27
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_14 :
    pcp074_odBoxOk 27
      ⟨159, 167, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_15 :
    pcp074_odBoxOk 27
      ⟨167, 175, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_16 :
    pcp074_odBoxOk 27
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od27_s0_17 :
    pcp074_odBoxOk 27
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp074_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨114, 115, 4, 20, 6, 0, false⟩, ⟨115, 117, 4, 20, 10, 0, false⟩,
   ⟨117, 119, 4, 19, 6, 0, false⟩, ⟨119, 123, 4, 19, 8, 1, false⟩, ⟨123, 127, 4, 18, 7, 0, false⟩,
   ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 6, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 167, 4, 9, 8, 0, false⟩,
   ⟨167, 175, 4, 7, 6, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp074_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 27 48 1 192 4 56 2 pcp074_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od27_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od27_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 27
        56 2 192 4) :=
  pcp074_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp074_od27_s0_boxes rfl pcp074_od27_s0_ok

theorem pcp074_od28_s0_0 :
    pcp074_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_1 :
    pcp074_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_2 :
    pcp074_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_3 :
    pcp074_odBoxOk 28
      ⟨61, 63, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_4 :
    pcp074_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_5 :
    pcp074_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_6 :
    pcp074_odBoxOk 28
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_7 :
    pcp074_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_8 :
    pcp074_odBoxOk 28
      ⟨71, 75, 2, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_9 :
    pcp074_odBoxOk 28
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_10 :
    pcp074_odBoxOk 28
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_11 :
    pcp074_odBoxOk 28
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_12 :
    pcp074_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od28_s0_13 :
    pcp074_odBoxOk 28
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp074_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 8, 0, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨60, 61, 2, 18, 6, 0, false⟩,
   ⟨61, 63, 2, 18, 7, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 5, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 75, 2, 13, 8, 1, false⟩,
   ⟨75, 79, 2, 11, 6, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp074_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 28 48 1 96 2 58 2 pcp074_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od28_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 28
        58 2 96 2) :=
  pcp074_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp074_od28_s0_boxes rfl pcp074_od28_s0_ok

theorem pcp074_od29_s0_0 :
    pcp074_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_1 :
    pcp074_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_2 :
    pcp074_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_3 :
    pcp074_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_4 :
    pcp074_odBoxOk 29
      ⟨127, 131, 4, 17, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_5 :
    pcp074_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_6 :
    pcp074_odBoxOk 29
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_7 :
    pcp074_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_8 :
    pcp074_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_9 :
    pcp074_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_10 :
    pcp074_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_11 :
    pcp074_odBoxOk 29
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_12 :
    pcp074_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_13 :
    pcp074_odBoxOk 29
      ⟨163, 171, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_14 :
    pcp074_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_15 :
    pcp074_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od29_s0_16 :
    pcp074_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨122, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 7, 0, false⟩,
   ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 131, 4, 17, 10, 0, false⟩,
   ⟨131, 135, 4, 16, 7, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 171, 4, 8, 8, 0, false⟩,
   ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp074_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 29 48 1 384 8 60 2 pcp074_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od29_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od29_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 29
        60 2 384 8) :=
  pcp074_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp074_od29_s0_boxes rfl pcp074_od29_s0_ok

theorem pcp074_od30_s0_0 :
    pcp074_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_1 :
    pcp074_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_2 :
    pcp074_odBoxOk 30
      ⟨32, 33, 1, 16, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_3 :
    pcp074_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_4 :
    pcp074_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_5 :
    pcp074_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_6 :
    pcp074_odBoxOk 30
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_7 :
    pcp074_odBoxOk 30
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_8 :
    pcp074_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_9 :
    pcp074_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_10 :
    pcp074_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od30_s0_11 :
    pcp074_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp074_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 0, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 10, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 7, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩,
   ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp074_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 30 48 1 48 1 62 2 pcp074_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od30_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od30_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 30
        62 2 48 1) :=
  pcp074_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp074_od30_s0_boxes rfl pcp074_od30_s0_ok

theorem pcp074_od31_s0_0 :
    pcp074_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_1 :
    pcp074_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_2 :
    pcp074_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_3 :
    pcp074_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_4 :
    pcp074_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_5 :
    pcp074_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_6 :
    pcp074_odBoxOk 31
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_7 :
    pcp074_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_8 :
    pcp074_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_9 :
    pcp074_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_10 :
    pcp074_odBoxOk 31
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_11 :
    pcp074_odBoxOk 31
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_12 :
    pcp074_odBoxOk 31
      ⟨167, 175, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_13 :
    pcp074_odBoxOk 31
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od31_s0_14 :
    pcp074_odBoxOk 31
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp074_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨130, 131, 4, 16, 5, 0, false⟩, ⟨131, 133, 4, 16, 7, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 8, 0, false⟩, ⟨139, 143, 4, 14, 7, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 175, 4, 7, 7, 1, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp074_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 31 48 1 192 4 64 2 pcp074_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od31_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od31_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 31
        64 2 192 4) :=
  pcp074_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp074_od31_s0_boxes rfl pcp074_od31_s0_ok

theorem pcp074_od32_s0_0 :
    pcp074_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_1 :
    pcp074_odBoxOk 32
      ⟨67, 68, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_2 :
    pcp074_odBoxOk 32
      ⟨34, 35, 1, 14, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_3 :
    pcp074_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_4 :
    pcp074_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_5 :
    pcp074_odBoxOk 32
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_6 :
    pcp074_odBoxOk 32
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_7 :
    pcp074_odBoxOk 32
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_8 :
    pcp074_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_9 :
    pcp074_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od32_s0_10 :
    pcp074_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 0, true⟩, ⟨67, 68, 2, 15, 8, 0, false⟩, ⟨34, 35, 1, 14, 11, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩,
   ⟨38, 40, 1, 10, 8, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp074_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 32 48 1 48 1 66 2 pcp074_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od32_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od32_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 32
        66 2 48 1) :=
  pcp074_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp074_od32_s0_boxes rfl pcp074_od32_s0_ok

theorem pcp074_od33_s0_0 :
    pcp074_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_1 :
    pcp074_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_2 :
    pcp074_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_3 :
    pcp074_odBoxOk 33
      ⟨141, 145, 4, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_4 :
    pcp074_odBoxOk 33
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_5 :
    pcp074_odBoxOk 33
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_6 :
    pcp074_odBoxOk 33
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_7 :
    pcp074_odBoxOk 33
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_8 :
    pcp074_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_9 :
    pcp074_odBoxOk 33
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_10 :
    pcp074_odBoxOk 33
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_11 :
    pcp074_odBoxOk 33
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_12 :
    pcp074_odBoxOk 33
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od33_s0_13 :
    pcp074_odBoxOk 33
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨138, 139, 4, 14, 5, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 145, 4, 13, 9, 1, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩,
   ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp074_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 33 48 1 384 8 68 2 pcp074_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od33_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od33_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 33
        68 2 384 8) :=
  pcp074_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp074_od33_s0_boxes rfl pcp074_od33_s0_ok

theorem pcp074_od34_s0_0 :
    pcp074_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_1 :
    pcp074_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_2 :
    pcp074_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_3 :
    pcp074_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_4 :
    pcp074_odBoxOk 34
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_5 :
    pcp074_odBoxOk 34
      ⟨39, 41, 1, 9, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_6 :
    pcp074_odBoxOk 34
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_7 :
    pcp074_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_8 :
    pcp074_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od34_s0_9 :
    pcp074_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 0, true⟩, ⟨71, 72, 2, 13, 7, 0, false⟩, ⟨36, 37, 1, 12, 9, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 9, 0, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp074_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 34 48 1 96 2 70 2 pcp074_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od34_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od34_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 34
        70 2 96 2) :=
  pcp074_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp074_od34_s0_boxes rfl pcp074_od34_s0_ok

theorem pcp074_od35_s0_0 :
    pcp074_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_1 :
    pcp074_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_2 :
    pcp074_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_3 :
    pcp074_odBoxOk 35
      ⟨149, 153, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_4 :
    pcp074_odBoxOk 35
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_5 :
    pcp074_odBoxOk 35
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_6 :
    pcp074_odBoxOk 35
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_7 :
    pcp074_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_8 :
    pcp074_odBoxOk 35
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_9 :
    pcp074_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_10 :
    pcp074_odBoxOk 35
      ⟨177, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od35_s0_11 :
    pcp074_odBoxOk 35
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨146, 147, 4, 12, 5, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 8, 1, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp074_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 35 48 1 192 4 72 2 pcp074_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od35_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od35_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 35
        72 2 192 4) :=
  pcp074_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp074_od35_s0_boxes rfl pcp074_od35_s0_ok

theorem pcp074_od36_s0_0 :
    pcp074_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_1 :
    pcp074_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_2 :
    pcp074_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_3 :
    pcp074_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_4 :
    pcp074_odBoxOk 36
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_5 :
    pcp074_odBoxOk 36
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_6 :
    pcp074_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_7 :
    pcp074_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od36_s0_8 :
    pcp074_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 8, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp074_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 36 48 1 96 2 74 2 pcp074_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od36_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od36_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 36
        74 2 96 2) :=
  pcp074_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp074_od36_s0_boxes rfl pcp074_od36_s0_ok

theorem pcp074_od37_s0_0 :
    pcp074_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_1 :
    pcp074_odBoxOk 37
      ⟨154, 155, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_2 :
    pcp074_odBoxOk 37
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_3 :
    pcp074_odBoxOk 37
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_4 :
    pcp074_odBoxOk 37
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_5 :
    pcp074_odBoxOk 37
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_6 :
    pcp074_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_7 :
    pcp074_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_8 :
    pcp074_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_9 :
    pcp074_odBoxOk 37
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od37_s0_10 :
    pcp074_odBoxOk 37
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp074_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨154, 155, 4, 10, 5, 0, false⟩, ⟨155, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 8, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 189, 4, 3, 3, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp074_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 37 48 1 192 4 76 2 pcp074_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od37_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 37
        76 2 192 4) :=
  pcp074_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp074_od37_s0_boxes rfl pcp074_od37_s0_ok

theorem pcp074_od38_s0_0 :
    pcp074_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od38_s0_1 :
    pcp074_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od38_s0_2 :
    pcp074_odBoxOk 38
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od38_s0_3 :
    pcp074_odBoxOk 38
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od38_s0_4 :
    pcp074_odBoxOk 38
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od38_s0_5 :
    pcp074_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od38_s0_6 :
    pcp074_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 0, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp074_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 38 48 1 48 1 78 2 pcp074_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od38_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od38_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 38
        78 2 48 1) :=
  pcp074_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp074_od38_s0_boxes rfl pcp074_od38_s0_ok

theorem pcp074_od39_s0_0 :
    pcp074_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_1 :
    pcp074_odBoxOk 39
      ⟨162, 163, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_2 :
    pcp074_odBoxOk 39
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_3 :
    pcp074_odBoxOk 39
      ⟨165, 169, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_4 :
    pcp074_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_5 :
    pcp074_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_6 :
    pcp074_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_7 :
    pcp074_odBoxOk 39
      ⟨181, 189, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp074_od39_s0_8 :
    pcp074_odBoxOk 39
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp074_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 5, 0, false⟩, ⟨163, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 7, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 189, 4, 3, 3, 1, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp074_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 39 48 1 192 4 80 2 pcp074_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od39_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 39
        80 2 192 4) :=
  pcp074_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp074_od39_s0_boxes rfl pcp074_od39_s0_ok

theorem pcp074_od40_s0_0 :
    pcp074_odBoxOk 40
      ⟨82, 83, 2, 7, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od40_s0_1 :
    pcp074_odBoxOk 40
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od40_s0_2 :
    pcp074_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od40_s0_3 :
    pcp074_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od40_s0_4 :
    pcp074_odBoxOk 40
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od40_s0_5 :
    pcp074_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 6, 0, true⟩, ⟨83, 84, 2, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp074_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 40 48 1 48 1 82 2 pcp074_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od40_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od40_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 40
        82 2 48 1) :=
  pcp074_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp074_od40_s0_boxes rfl pcp074_od40_s0_ok

theorem pcp074_od41_s0_0 :
    pcp074_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od41_s0_1 :
    pcp074_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od41_s0_2 :
    pcp074_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od41_s0_3 :
    pcp074_odBoxOk 41
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od41_s0_4 :
    pcp074_odBoxOk 41
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od41_s0_5 :
    pcp074_odBoxOk 41
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od41_s0_6 :
    pcp074_odBoxOk 41
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨170, 171, 4, 6, 5, 0, false⟩, ⟨171, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp074_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 41 48 1 192 4 84 2 pcp074_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od41_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 41
        84 2 192 4) :=
  pcp074_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp074_od41_s0_boxes rfl pcp074_od41_s0_ok

theorem pcp074_od42_s0_0 :
    pcp074_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od42_s0_1 :
    pcp074_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od42_s0_2 :
    pcp074_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od42_s0_3 :
    pcp074_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od42_s0_4 :
    pcp074_odBoxOk 42
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp074_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp074_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 42 48 1 48 1 86 2 pcp074_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od42_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od42_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 42
        86 2 48 1) :=
  pcp074_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp074_od42_s0_boxes rfl pcp074_od42_s0_ok

theorem pcp074_od43_s0_0 :
    pcp074_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od43_s0_1 :
    pcp074_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od43_s0_2 :
    pcp074_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od43_s0_3 :
    pcp074_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od43_s0_4 :
    pcp074_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od43_s0_5 :
    pcp074_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp074_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 0, false⟩, ⟨179, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp074_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 43 48 1 384 8 88 2 pcp074_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od43_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 43
        88 2 384 8) :=
  pcp074_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp074_od43_s0_boxes rfl pcp074_od43_s0_ok

theorem pcp074_od44_s0_0 :
    pcp074_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od44_s0_1 :
    pcp074_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od44_s0_2 :
    pcp074_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od44_s0_3 :
    pcp074_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp074_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp074_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 44 48 1 48 1 90 2 pcp074_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od44_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 44
        90 2 48 1) :=
  pcp074_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp074_od44_s0_boxes rfl pcp074_od44_s0_ok

theorem pcp074_od45_s0_0 :
    pcp074_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od45_s0_1 :
    pcp074_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od45_s0_2 :
    pcp074_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp074_od45_s0_3 :
    pcp074_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp074_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨186, 187, 4, 2, 2, 0, false⟩, ⟨187, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp074_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 45 48 1 192 4 92 2 pcp074_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od45_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 45
        92 2 192 4) :=
  pcp074_oddSeg 45 92 2 (by decide) 192 4 (by decide)
    pcp074_od45_s0_boxes rfl pcp074_od45_s0_ok

theorem pcp074_od46_s0_0 :
    pcp074_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp074_od46_s0_1 :
    pcp074_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp074_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp074_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp074_pPos pcp074_pNeg pcp074_pPosCol pcp074_pNegCol
      5170 5184 13925 13940 10000 46 48 1 96 2 94 2 pcp074_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp074_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp074_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp074_od46_s0 :
    OnRect 5170 5184 13925 13940 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp074_alpha 48 1 46
        94 2 96 2) :=
  pcp074_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp074_od46_s0_boxes rfl pcp074_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
