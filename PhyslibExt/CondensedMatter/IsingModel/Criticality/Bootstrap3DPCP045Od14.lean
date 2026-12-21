/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od24_s0_0 :
    pcp045_odBoxOk 24
      ⟨50, 51, 2, 23, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_1 :
    pcp045_odBoxOk 24
      ⟨51, 52, 2, 23, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_2 :
    pcp045_odBoxOk 24
      ⟨52, 53, 2, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_3 :
    pcp045_odBoxOk 24
      ⟨53, 55, 2, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_4 :
    pcp045_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_5 :
    pcp045_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_6 :
    pcp045_odBoxOk 24
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_7 :
    pcp045_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_8 :
    pcp045_odBoxOk 24
      ⟨63, 67, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_9 :
    pcp045_odBoxOk 24
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_10 :
    pcp045_odBoxOk 24
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_11 :
    pcp045_odBoxOk 24
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_12 :
    pcp045_odBoxOk 24
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_13 :
    pcp045_odBoxOk 24
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_14 :
    pcp045_odBoxOk 24
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od24_s0_15 :
    pcp045_odBoxOk 24
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp045_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 10, 1, true⟩, ⟨51, 52, 2, 23, 9, 1, false⟩, ⟨52, 53, 2, 22, 6, 1, false⟩,
   ⟨53, 55, 2, 22, 8, 1, false⟩, ⟨55, 57, 2, 21, 7, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 67, 2, 17, 8, 1, false⟩,
   ⟨67, 71, 2, 15, 7, 0, false⟩, ⟨71, 75, 2, 13, 6, 0, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩,
   ⟨79, 83, 2, 9, 5, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp045_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 24 48 1 96 2 50 2 pcp045_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od24_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od24_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 24
        50 2 96 2) :=
  pcp045_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp045_od24_s0_boxes rfl pcp045_od24_s0_ok

theorem pcp045_od25_s0_0 :
    pcp045_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_1 :
    pcp045_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_2 :
    pcp045_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_3 :
    pcp045_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_4 :
    pcp045_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_5 :
    pcp045_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_6 :
    pcp045_odBoxOk 25
      ⟨115, 117, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_7 :
    pcp045_odBoxOk 25
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_8 :
    pcp045_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_9 :
    pcp045_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_10 :
    pcp045_odBoxOk 25
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_11 :
    pcp045_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_12 :
    pcp045_odBoxOk 25
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_13 :
    pcp045_odBoxOk 25
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_14 :
    pcp045_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_15 :
    pcp045_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_16 :
    pcp045_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_17 :
    pcp045_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_18 :
    pcp045_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_19 :
    pcp045_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_20 :
    pcp045_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_21 :
    pcp045_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_22 :
    pcp045_odBoxOk 25
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_23 :
    pcp045_odBoxOk 25
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_24 :
    pcp045_odBoxOk 25
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od25_s0_25 :
    pcp045_odBoxOk 25
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 5, 1, false⟩, ⟨117, 119, 4, 19, 7, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩,
   ⟨121, 125, 4, 18, 7, 1, false⟩, ⟨125, 129, 4, 17, 7, 1, false⟩, ⟨129, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 137, 4, 15, 7, 0, false⟩, ⟨137, 141, 4, 14, 7, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩,
   ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 25 48 1 192 4 52 2 pcp045_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od25_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od25_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 25
        52 2 192 4) :=
  pcp045_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp045_od25_s0_boxes rfl pcp045_od25_s0_ok

theorem pcp045_od26_s0_0 :
    pcp045_odBoxOk 26
      ⟨54, 55, 2, 21, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_1 :
    pcp045_odBoxOk 26
      ⟨55, 56, 2, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_2 :
    pcp045_odBoxOk 26
      ⟨56, 57, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_3 :
    pcp045_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_4 :
    pcp045_odBoxOk 26
      ⟨59, 61, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_5 :
    pcp045_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_6 :
    pcp045_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_7 :
    pcp045_odBoxOk 26
      ⟨65, 69, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_8 :
    pcp045_odBoxOk 26
      ⟨69, 73, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_9 :
    pcp045_odBoxOk 26
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_10 :
    pcp045_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_11 :
    pcp045_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_12 :
    pcp045_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_13 :
    pcp045_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od26_s0_14 :
    pcp045_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 8, 1, true⟩, ⟨55, 56, 2, 21, 8, 1, false⟩, ⟨56, 57, 2, 20, 7, 0, false⟩,
   ⟨57, 59, 2, 20, 7, 1, false⟩, ⟨59, 61, 2, 19, 6, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 69, 2, 16, 8, 1, false⟩, ⟨69, 73, 2, 14, 7, 0, false⟩,
   ⟨73, 77, 2, 12, 6, 0, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩,
   ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 26 48 1 192 4 54 2 pcp045_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od26_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od26_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 26
        54 2 192 4) :=
  pcp045_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp045_od26_s0_boxes rfl pcp045_od26_s0_ok

theorem pcp045_od27_s0_0 :
    pcp045_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_1 :
    pcp045_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_2 :
    pcp045_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_3 :
    pcp045_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_4 :
    pcp045_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_5 :
    pcp045_odBoxOk 27
      ⟨121, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_6 :
    pcp045_odBoxOk 27
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_7 :
    pcp045_odBoxOk 27
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_8 :
    pcp045_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_9 :
    pcp045_odBoxOk 27
      ⟨133, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_10 :
    pcp045_odBoxOk 27
      ⟨137, 141, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_11 :
    pcp045_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_12 :
    pcp045_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_13 :
    pcp045_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_14 :
    pcp045_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_15 :
    pcp045_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_16 :
    pcp045_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_17 :
    pcp045_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_18 :
    pcp045_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_19 :
    pcp045_odBoxOk 27
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_20 :
    pcp045_odBoxOk 27
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_21 :
    pcp045_odBoxOk 27
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od27_s0_22 :
    pcp045_odBoxOk 27
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 1, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 5, 1, false⟩,
   ⟨123, 125, 4, 18, 7, 0, false⟩, ⟨125, 129, 4, 17, 8, 1, false⟩, ⟨129, 133, 4, 16, 7, 1, false⟩,
   ⟨133, 137, 4, 15, 6, 1, false⟩, ⟨137, 141, 4, 14, 9, 0, false⟩, ⟨141, 145, 4, 13, 7, 0, false⟩,
   ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 27 48 1 192 4 56 2 pcp045_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od27_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od27_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 27
        56 2 192 4) :=
  pcp045_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp045_od27_s0_boxes rfl pcp045_od27_s0_ok

theorem pcp045_od28_s0_0 :
    pcp045_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_1 :
    pcp045_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_2 :
    pcp045_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_3 :
    pcp045_odBoxOk 28
      ⟨61, 63, 2, 18, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_4 :
    pcp045_odBoxOk 28
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_5 :
    pcp045_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_6 :
    pcp045_odBoxOk 28
      ⟨67, 71, 2, 15, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_7 :
    pcp045_odBoxOk 28
      ⟨71, 75, 2, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_8 :
    pcp045_odBoxOk 28
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_9 :
    pcp045_odBoxOk 28
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_10 :
    pcp045_odBoxOk 28
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_11 :
    pcp045_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od28_s0_12 :
    pcp045_odBoxOk 28
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp045_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 8, 1, true⟩, ⟨59, 60, 2, 19, 8, 1, false⟩, ⟨60, 61, 2, 18, 6, 0, false⟩,
   ⟨61, 63, 2, 18, 9, 0, false⟩, ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩,
   ⟨67, 71, 2, 15, 9, 1, false⟩, ⟨71, 75, 2, 13, 7, 0, false⟩, ⟨75, 79, 2, 11, 6, 0, false⟩,
   ⟨79, 83, 2, 9, 6, 0, false⟩, ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩,
   ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp045_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 28 48 1 96 2 58 2 pcp045_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od28_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od28_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 28
        58 2 96 2) :=
  pcp045_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp045_od28_s0_boxes rfl pcp045_od28_s0_ok

theorem pcp045_od29_s0_0 :
    pcp045_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_1 :
    pcp045_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_2 :
    pcp045_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_3 :
    pcp045_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_4 :
    pcp045_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_5 :
    pcp045_odBoxOk 29
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_6 :
    pcp045_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_7 :
    pcp045_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_8 :
    pcp045_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_9 :
    pcp045_odBoxOk 29
      ⟨143, 147, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_10 :
    pcp045_odBoxOk 29
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_11 :
    pcp045_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_12 :
    pcp045_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_13 :
    pcp045_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_14 :
    pcp045_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_15 :
    pcp045_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_16 :
    pcp045_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_17 :
    pcp045_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_18 :
    pcp045_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_19 :
    pcp045_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od29_s0_20 :
    pcp045_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 1, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 7, 0, false⟩,
   ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩, ⟨139, 143, 4, 14, 6, 1, false⟩,
   ⟨143, 147, 4, 13, 8, 0, false⟩, ⟨147, 151, 4, 12, 7, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp045_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 29 48 1 192 4 60 2 pcp045_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od29_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od29_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 29
        60 2 192 4) :=
  pcp045_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp045_od29_s0_boxes rfl pcp045_od29_s0_ok

theorem pcp045_od30_s0_0 :
    pcp045_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_1 :
    pcp045_odBoxOk 30
      ⟨63, 64, 2, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_2 :
    pcp045_odBoxOk 30
      ⟨32, 33, 1, 16, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_3 :
    pcp045_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_4 :
    pcp045_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_5 :
    pcp045_odBoxOk 30
      ⟨35, 37, 1, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_6 :
    pcp045_odBoxOk 30
      ⟨37, 39, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_7 :
    pcp045_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_8 :
    pcp045_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_9 :
    pcp045_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od30_s0_10 :
    pcp045_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp045_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 1, true⟩, ⟨63, 64, 2, 17, 7, 1, false⟩, ⟨32, 33, 1, 16, 10, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 37, 1, 13, 9, 1, false⟩,
   ⟨37, 39, 1, 11, 7, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp045_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 30 48 1 48 1 62 2 pcp045_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od30_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od30_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 30
        62 2 48 1) :=
  pcp045_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp045_od30_s0_boxes rfl pcp045_od30_s0_ok

theorem pcp045_od31_s0_0 :
    pcp045_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_1 :
    pcp045_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_2 :
    pcp045_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_3 :
    pcp045_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_4 :
    pcp045_odBoxOk 31
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_5 :
    pcp045_odBoxOk 31
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_6 :
    pcp045_odBoxOk 31
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_7 :
    pcp045_odBoxOk 31
      ⟨145, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_8 :
    pcp045_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_9 :
    pcp045_odBoxOk 31
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_10 :
    pcp045_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_11 :
    pcp045_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_12 :
    pcp045_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_13 :
    pcp045_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_14 :
    pcp045_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_15 :
    pcp045_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_16 :
    pcp045_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_17 :
    pcp045_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od31_s0_18 :
    pcp045_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp045_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 0, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 141, 4, 14, 7, 1, false⟩,
   ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 6, 1, false⟩, ⟨149, 153, 4, 11, 7, 0, false⟩,
   ⟨153, 157, 4, 10, 7, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp045_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 31 48 1 384 8 64 2 pcp045_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od31_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od31_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 31
        64 2 384 8) :=
  pcp045_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp045_od31_s0_boxes rfl pcp045_od31_s0_ok

theorem pcp045_od32_s0_0 :
    pcp045_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_1 :
    pcp045_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_2 :
    pcp045_odBoxOk 32
      ⟨34, 35, 1, 14, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_3 :
    pcp045_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_4 :
    pcp045_odBoxOk 32
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_5 :
    pcp045_odBoxOk 32
      ⟨37, 39, 1, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_6 :
    pcp045_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_7 :
    pcp045_odBoxOk 32
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_8 :
    pcp045_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od32_s0_9 :
    pcp045_odBoxOk 32
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp045_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 3, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 9, 1, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 39, 1, 11, 8, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp045_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 32 48 1 48 1 66 2 pcp045_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od32_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od32_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 32
        66 2 48 1) :=
  pcp045_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp045_od32_s0_boxes rfl pcp045_od32_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
