/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od25_s0_0 :
    pcp015_odBoxOk 25
      ⟨52, 53, 2, 22, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_1 :
    pcp015_odBoxOk 25
      ⟨106, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_2 :
    pcp015_odBoxOk 25
      ⟨107, 109, 4, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_3 :
    pcp015_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_4 :
    pcp015_odBoxOk 25
      ⟨111, 113, 4, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_5 :
    pcp015_odBoxOk 25
      ⟨113, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_6 :
    pcp015_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_7 :
    pcp015_odBoxOk 25
      ⟨117, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_8 :
    pcp015_odBoxOk 25
      ⟨121, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_9 :
    pcp015_odBoxOk 25
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_10 :
    pcp015_odBoxOk 25
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_11 :
    pcp015_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_12 :
    pcp015_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_13 :
    pcp015_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_14 :
    pcp015_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_15 :
    pcp015_odBoxOk 25
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_16 :
    pcp015_odBoxOk 25
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_17 :
    pcp015_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_18 :
    pcp015_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_19 :
    pcp015_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_20 :
    pcp015_odBoxOk 25
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_21 :
    pcp015_odBoxOk 25
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_22 :
    pcp015_odBoxOk 25
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od25_s0_23 :
    pcp015_odBoxOk 25
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 7, 1, true⟩, ⟨106, 107, 4, 22, 6, 1, false⟩, ⟨107, 109, 4, 22, 7, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 8, 0, false⟩, ⟨113, 115, 4, 20, 7, 0, false⟩,
   ⟨115, 117, 4, 20, 6, 0, false⟩, ⟨117, 121, 4, 19, 8, 1, false⟩, ⟨121, 125, 4, 18, 7, 1, false⟩,
   ⟨125, 129, 4, 17, 7, 0, false⟩, ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp015_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 25 48 1 384 8 52 2 pcp015_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od25_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od25_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 25
        52 2 384 8) :=
  pcp015_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp015_od25_s0_boxes rfl pcp015_od25_s0_ok

theorem pcp015_od26_s0_0 :
    pcp015_odBoxOk 26
      ⟨54, 55, 2, 21, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_1 :
    pcp015_odBoxOk 26
      ⟨55, 56, 2, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_2 :
    pcp015_odBoxOk 26
      ⟨56, 57, 2, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_3 :
    pcp015_odBoxOk 26
      ⟨57, 59, 2, 20, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_4 :
    pcp015_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_5 :
    pcp015_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_6 :
    pcp015_odBoxOk 26
      ⟨63, 65, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_7 :
    pcp015_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_8 :
    pcp015_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_9 :
    pcp015_odBoxOk 26
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_10 :
    pcp015_odBoxOk 26
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_11 :
    pcp015_odBoxOk 26
      ⟨73, 77, 2, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_12 :
    pcp015_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_13 :
    pcp015_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_14 :
    pcp015_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_15 :
    pcp015_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od26_s0_16 :
    pcp015_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 10, 1, true⟩, ⟨55, 56, 2, 21, 9, 1, false⟩, ⟨56, 57, 2, 20, 6, 1, false⟩,
   ⟨57, 59, 2, 20, 10, 1, false⟩, ⟨59, 61, 2, 19, 7, 1, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 6, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 77, 2, 12, 8, 0, false⟩,
   ⟨77, 81, 2, 10, 6, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp015_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 26 48 1 192 4 54 2 pcp015_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od26_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od26_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 26
        54 2 192 4) :=
  pcp015_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp015_od26_s0_boxes rfl pcp015_od26_s0_ok

theorem pcp015_od27_s0_0 :
    pcp015_odBoxOk 27
      ⟨56, 57, 2, 20, 9, 3, true⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_1 :
    pcp015_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_2 :
    pcp015_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_3 :
    pcp015_odBoxOk 27
      ⟨117, 119, 4, 19, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_4 :
    pcp015_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_5 :
    pcp015_odBoxOk 27
      ⟨121, 125, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_6 :
    pcp015_odBoxOk 27
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_7 :
    pcp015_odBoxOk 27
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_8 :
    pcp015_odBoxOk 27
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_9 :
    pcp015_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_10 :
    pcp015_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_11 :
    pcp015_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_12 :
    pcp015_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_13 :
    pcp015_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_14 :
    pcp015_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_15 :
    pcp015_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_16 :
    pcp015_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_17 :
    pcp015_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_18 :
    pcp015_odBoxOk 27
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_19 :
    pcp015_odBoxOk 27
      ⟨177, 185, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od27_s0_20 :
    pcp015_odBoxOk 27
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 9, 3, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 9, 0, false⟩, ⟨119, 121, 4, 19, 7, 0, false⟩, ⟨121, 125, 4, 18, 9, 1, false⟩,
   ⟨125, 129, 4, 17, 7, 1, false⟩, ⟨129, 133, 4, 16, 8, 0, false⟩, ⟨133, 137, 4, 15, 7, 0, false⟩,
   ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 4, 0, false⟩, ⟨177, 185, 4, 4, 4, 1, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp015_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 27 48 1 192 4 56 2 pcp015_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od27_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od27_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 27
        56 2 192 4) :=
  pcp015_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp015_od27_s0_boxes rfl pcp015_od27_s0_ok

theorem pcp015_od28_s0_0 :
    pcp015_odBoxOk 28
      ⟨58, 59, 2, 19, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_1 :
    pcp015_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_2 :
    pcp015_odBoxOk 28
      ⟨60, 61, 2, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_3 :
    pcp015_odBoxOk 28
      ⟨61, 63, 2, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_4 :
    pcp015_odBoxOk 28
      ⟨63, 65, 2, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_5 :
    pcp015_odBoxOk 28
      ⟨65, 67, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_6 :
    pcp015_odBoxOk 28
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_7 :
    pcp015_odBoxOk 28
      ⟨69, 71, 2, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_8 :
    pcp015_odBoxOk 28
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_9 :
    pcp015_odBoxOk 28
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_10 :
    pcp015_odBoxOk 28
      ⟨75, 79, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_11 :
    pcp015_odBoxOk 28
      ⟨79, 83, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_12 :
    pcp015_odBoxOk 28
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_13 :
    pcp015_odBoxOk 28
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od28_s0_14 :
    pcp015_odBoxOk 28
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp015_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 8, 1, true⟩, ⟨59, 60, 2, 19, 8, 1, false⟩, ⟨60, 61, 2, 18, 7, 0, false⟩,
   ⟨61, 63, 2, 18, 8, 1, false⟩, ⟨63, 65, 2, 17, 7, 0, false⟩, ⟨65, 67, 2, 16, 6, 0, false⟩,
   ⟨67, 69, 2, 15, 6, 0, false⟩, ⟨69, 71, 2, 14, 5, 0, false⟩, ⟨71, 73, 2, 13, 5, 0, false⟩,
   ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 79, 2, 11, 8, 0, false⟩, ⟨79, 83, 2, 9, 6, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp015_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 28 48 1 96 2 58 2 pcp015_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od28_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od28_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 28
        58 2 96 2) :=
  pcp015_oddSeg 28 58 2 (by decide) 96 2 (by decide)
    pcp015_od28_s0_boxes rfl pcp015_od28_s0_ok

theorem pcp015_od29_s0_0 :
    pcp015_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_1 :
    pcp015_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_2 :
    pcp015_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_3 :
    pcp015_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_4 :
    pcp015_odBoxOk 29
      ⟨127, 131, 4, 17, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_5 :
    pcp015_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_6 :
    pcp015_odBoxOk 29
      ⟨135, 139, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_7 :
    pcp015_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_8 :
    pcp015_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_9 :
    pcp015_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_10 :
    pcp015_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_11 :
    pcp015_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_12 :
    pcp015_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_13 :
    pcp015_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_14 :
    pcp015_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_15 :
    pcp015_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_16 :
    pcp015_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_17 :
    pcp015_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_18 :
    pcp015_odBoxOk 29
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od29_s0_19 :
    pcp015_odBoxOk 29
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp015_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 7, 0, false⟩, ⟨127, 131, 4, 17, 10, 1, false⟩,
   ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 8, 0, false⟩, ⟨139, 143, 4, 14, 7, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 191, 4, 3, 3, 1, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp015_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 29 48 1 192 4 60 2 pcp015_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od29_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od29_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 29
        60 2 192 4) :=
  pcp015_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp015_od29_s0_boxes rfl pcp015_od29_s0_ok

theorem pcp015_od30_s0_0 :
    pcp015_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_1 :
    pcp015_odBoxOk 30
      ⟨63, 64, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_2 :
    pcp015_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_3 :
    pcp015_odBoxOk 30
      ⟨65, 67, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_4 :
    pcp015_odBoxOk 30
      ⟨67, 69, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_5 :
    pcp015_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_6 :
    pcp015_odBoxOk 30
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_7 :
    pcp015_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_8 :
    pcp015_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_9 :
    pcp015_odBoxOk 30
      ⟨77, 81, 2, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_10 :
    pcp015_odBoxOk 30
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_11 :
    pcp015_odBoxOk 30
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_12 :
    pcp015_odBoxOk 30
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od30_s0_13 :
    pcp015_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 1, true⟩, ⟨63, 64, 2, 17, 8, 1, false⟩, ⟨64, 65, 2, 16, 6, 0, false⟩,
   ⟨65, 67, 2, 16, 7, 1, false⟩, ⟨67, 69, 2, 15, 7, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 81, 2, 10, 8, 0, false⟩, ⟨81, 85, 2, 8, 6, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp015_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 30 48 1 192 4 62 2 pcp015_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od30_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od30_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 30
        62 2 192 4) :=
  pcp015_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp015_od30_s0_boxes rfl pcp015_od30_s0_ok

theorem pcp015_od31_s0_0 :
    pcp015_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_1 :
    pcp015_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_2 :
    pcp015_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_3 :
    pcp015_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_4 :
    pcp015_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_5 :
    pcp015_odBoxOk 31
      ⟨139, 143, 4, 14, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_6 :
    pcp015_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_7 :
    pcp015_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_8 :
    pcp015_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_9 :
    pcp015_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_10 :
    pcp015_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_11 :
    pcp015_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_12 :
    pcp015_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_13 :
    pcp015_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_14 :
    pcp015_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_15 :
    pcp015_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_16 :
    pcp015_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od31_s0_17 :
    pcp015_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩,
   ⟨139, 143, 4, 14, 11, 0, false⟩, ⟨143, 147, 4, 13, 7, 0, false⟩,
   ⟨147, 151, 4, 12, 7, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp015_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 31 48 1 192 4 64 2 pcp015_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od31_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od31_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 31
        64 2 192 4) :=
  pcp015_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp015_od31_s0_boxes rfl pcp015_od31_s0_ok

theorem pcp015_od32_s0_0 :
    pcp015_odBoxOk 32
      ⟨66, 67, 2, 15, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_1 :
    pcp015_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_2 :
    pcp015_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_3 :
    pcp015_odBoxOk 32
      ⟨69, 71, 2, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_4 :
    pcp015_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_5 :
    pcp015_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_6 :
    pcp015_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_7 :
    pcp015_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_8 :
    pcp015_odBoxOk 32
      ⟨79, 83, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_9 :
    pcp015_odBoxOk 32
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_10 :
    pcp015_odBoxOk 32
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od32_s0_11 :
    pcp015_odBoxOk 32
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp015_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 9, 0, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 9, 0, false⟩, ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 83, 2, 9, 8, 0, false⟩,
   ⟨83, 87, 2, 7, 6, 0, false⟩, ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp015_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 32 48 1 96 2 66 2 pcp015_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od32_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od32_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 32
        66 2 96 2) :=
  pcp015_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp015_od32_s0_boxes rfl pcp015_od32_s0_ok

theorem pcp015_od33_s0_0 :
    pcp015_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_1 :
    pcp015_odBoxOk 33
      ⟨138, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_2 :
    pcp015_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_3 :
    pcp015_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_4 :
    pcp015_odBoxOk 33
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_5 :
    pcp015_odBoxOk 33
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_6 :
    pcp015_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_7 :
    pcp015_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_8 :
    pcp015_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_9 :
    pcp015_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_10 :
    pcp015_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_11 :
    pcp015_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_12 :
    pcp015_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_13 :
    pcp015_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_14 :
    pcp015_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od33_s0_15 :
    pcp015_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 7, 0, true⟩, ⟨138, 139, 4, 14, 7, 0, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 8, 0, false⟩,
   ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp015_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 33 48 1 192 4 68 2 pcp015_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od33_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 33
        68 2 192 4) :=
  pcp015_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp015_od33_s0_boxes rfl pcp015_od33_s0_ok

theorem pcp015_od34_s0_0 :
    pcp015_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_1 :
    pcp015_odBoxOk 34
      ⟨71, 72, 2, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_2 :
    pcp015_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_3 :
    pcp015_odBoxOk 34
      ⟨37, 38, 1, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_4 :
    pcp015_odBoxOk 34
      ⟨38, 39, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_5 :
    pcp015_odBoxOk 34
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_6 :
    pcp015_odBoxOk 34
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_7 :
    pcp015_odBoxOk 34
      ⟨41, 43, 1, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_8 :
    pcp015_odBoxOk 34
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_9 :
    pcp015_odBoxOk 34
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od34_s0_10 :
    pcp015_odBoxOk 34
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 0, true⟩, ⟨71, 72, 2, 13, 7, 1, false⟩, ⟨36, 37, 1, 12, 9, 1, false⟩,
   ⟨37, 38, 1, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 6, 0, false⟩, ⟨39, 40, 1, 9, 6, 0, false⟩,
   ⟨40, 41, 1, 8, 5, 0, false⟩, ⟨41, 43, 1, 7, 7, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨90, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp015_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 34 48 1 96 2 70 2 pcp015_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od34_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od34_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 34
        70 2 96 2) :=
  pcp015_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp015_od34_s0_boxes rfl pcp015_od34_s0_ok

theorem pcp015_od35_s0_0 :
    pcp015_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_1 :
    pcp015_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_2 :
    pcp015_odBoxOk 35
      ⟨147, 149, 4, 12, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_3 :
    pcp015_odBoxOk 35
      ⟨149, 153, 4, 11, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_4 :
    pcp015_odBoxOk 35
      ⟨153, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_5 :
    pcp015_odBoxOk 35
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_6 :
    pcp015_odBoxOk 35
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_7 :
    pcp015_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_8 :
    pcp015_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_9 :
    pcp015_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_10 :
    pcp015_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_11 :
    pcp015_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od35_s0_12 :
    pcp015_odBoxOk 35
      ⟨185, 192, 4, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp015_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 7, 0, true⟩, ⟨146, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 11, 0, false⟩,
   ⟨149, 153, 4, 11, 10, 1, false⟩, ⟨153, 157, 4, 10, 8, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 1, false⟩]
theorem pcp015_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 35 48 1 192 4 72 2 pcp015_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od35_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od35_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 35
        72 2 192 4) :=
  pcp015_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp015_od35_s0_boxes rfl pcp015_od35_s0_ok

theorem pcp015_od36_s0_0 :
    pcp015_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_1 :
    pcp015_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_2 :
    pcp015_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_3 :
    pcp015_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_4 :
    pcp015_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_5 :
    pcp015_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_6 :
    pcp015_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_7 :
    pcp015_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od36_s0_8 :
    pcp015_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 8, 0, true⟩, ⟨75, 76, 2, 11, 7, 1, false⟩, ⟨38, 39, 1, 10, 8, 1, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 6, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp015_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 36 48 1 48 1 74 2 pcp015_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od36_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od36_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 36
        74 2 48 1) :=
  pcp015_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp015_od36_s0_boxes rfl pcp015_od36_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
