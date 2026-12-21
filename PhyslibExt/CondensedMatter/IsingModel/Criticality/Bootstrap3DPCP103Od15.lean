/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP103Core

/-!
# Parent Odd Continuum Chunk 15 for `[64/125,1027/2000]x[219/160,1101/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp103_od25_s0_0 :
    pcp103_odBoxOk 25
      ⟨52, 53, 2, 22, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_1 :
    pcp103_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_2 :
    pcp103_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_3 :
    pcp103_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_4 :
    pcp103_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_5 :
    pcp103_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_6 :
    pcp103_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_7 :
    pcp103_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_8 :
    pcp103_odBoxOk 25
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_9 :
    pcp103_odBoxOk 25
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_10 :
    pcp103_odBoxOk 25
      ⟨123, 125, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_11 :
    pcp103_odBoxOk 25
      ⟨125, 127, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_12 :
    pcp103_odBoxOk 25
      ⟨127, 129, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_13 :
    pcp103_odBoxOk 25
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_14 :
    pcp103_odBoxOk 25
      ⟨133, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_15 :
    pcp103_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_16 :
    pcp103_odBoxOk 25
      ⟨141, 145, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_17 :
    pcp103_odBoxOk 25
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_18 :
    pcp103_odBoxOk 25
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_19 :
    pcp103_odBoxOk 25
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_20 :
    pcp103_odBoxOk 25
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_21 :
    pcp103_odBoxOk 25
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_22 :
    pcp103_odBoxOk 25
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_23 :
    pcp103_odBoxOk 25
      ⟨169, 177, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_24 :
    pcp103_odBoxOk 25
      ⟨354, 369, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od25_s0_25 :
    pcp103_odBoxOk 25
      ⟨369, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 6, 1, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩,
   ⟨121, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 5, 1, false⟩, ⟨125, 127, 4, 17, 5, 1, false⟩,
   ⟨127, 129, 4, 17, 5, 1, false⟩, ⟨129, 133, 4, 16, 8, 1, false⟩, ⟨133, 137, 4, 15, 7, 1, false⟩,
   ⟨137, 141, 4, 14, 6, 1, false⟩, ⟨141, 145, 4, 13, 6, 1, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 177, 4, 6, 6, 1, false⟩,
   ⟨354, 369, 8, 4, 4, 0, false⟩, ⟨369, 384, 8, 2, 2, 0, false⟩]
theorem pcp103_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 25 48 1 384 8 52 2 pcp103_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od25_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od25_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 25
        52 2 384 8) :=
  pcp103_oddSeg 25 52 2 (by decide) 384 8 (by decide)
    pcp103_od25_s0_boxes rfl pcp103_od25_s0_ok

theorem pcp103_od26_s0_0 :
    pcp103_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_1 :
    pcp103_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_2 :
    pcp103_odBoxOk 26
      ⟨56, 57, 2, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_3 :
    pcp103_odBoxOk 26
      ⟨57, 59, 2, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_4 :
    pcp103_odBoxOk 26
      ⟨59, 61, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_5 :
    pcp103_odBoxOk 26
      ⟨61, 63, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_6 :
    pcp103_odBoxOk 26
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_7 :
    pcp103_odBoxOk 26
      ⟨65, 67, 2, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_8 :
    pcp103_odBoxOk 26
      ⟨67, 69, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_9 :
    pcp103_odBoxOk 26
      ⟨69, 73, 2, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_10 :
    pcp103_odBoxOk 26
      ⟨73, 77, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_11 :
    pcp103_odBoxOk 26
      ⟨77, 81, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_12 :
    pcp103_odBoxOk 26
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_13 :
    pcp103_odBoxOk 26
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_14 :
    pcp103_odBoxOk 26
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od26_s0_15 :
    pcp103_odBoxOk 26
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨56, 57, 2, 20, 5, 1, false⟩,
   ⟨57, 59, 2, 20, 7, 1, false⟩, ⟨59, 61, 2, 19, 7, 0, false⟩, ⟨61, 63, 2, 18, 6, 0, false⟩,
   ⟨63, 65, 2, 17, 5, 0, false⟩, ⟨65, 67, 2, 16, 5, 0, false⟩, ⟨67, 69, 2, 15, 5, 0, false⟩,
   ⟨69, 73, 2, 14, 8, 1, false⟩, ⟨73, 77, 2, 12, 7, 0, false⟩, ⟨77, 81, 2, 10, 6, 0, false⟩,
   ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp103_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 26 48 1 192 4 54 2 pcp103_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od26_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od26_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 26
        54 2 192 4) :=
  pcp103_oddSeg 26 54 2 (by decide) 192 4 (by decide)
    pcp103_od26_s0_boxes rfl pcp103_od26_s0_ok

theorem pcp103_od27_s0_0 :
    pcp103_odBoxOk 27
      ⟨56, 57, 2, 20, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_1 :
    pcp103_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_2 :
    pcp103_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_3 :
    pcp103_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_4 :
    pcp103_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_5 :
    pcp103_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_6 :
    pcp103_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_7 :
    pcp103_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_8 :
    pcp103_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_9 :
    pcp103_odBoxOk 27
      ⟨129, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_10 :
    pcp103_odBoxOk 27
      ⟨131, 133, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_11 :
    pcp103_odBoxOk 27
      ⟨133, 135, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_12 :
    pcp103_odBoxOk 27
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_13 :
    pcp103_odBoxOk 27
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_14 :
    pcp103_odBoxOk 27
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_15 :
    pcp103_odBoxOk 27
      ⟨147, 151, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_16 :
    pcp103_odBoxOk 27
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_17 :
    pcp103_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_18 :
    pcp103_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_19 :
    pcp103_odBoxOk 27
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_20 :
    pcp103_odBoxOk 27
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_21 :
    pcp103_odBoxOk 27
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_22 :
    pcp103_odBoxOk 27
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_23 :
    pcp103_odBoxOk 27
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od27_s0_24 :
    pcp103_odBoxOk 27
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 6, 1, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩,
   ⟨129, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 5, 1, false⟩, ⟨133, 135, 4, 15, 5, 1, false⟩,
   ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 6, 1, false⟩,
   ⟨147, 151, 4, 12, 6, 1, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 4, 0, false⟩, ⟨179, 187, 4, 4, 4, 1, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp103_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 27 48 1 192 4 56 2 pcp103_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od27_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od27_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 27
        56 2 192 4) :=
  pcp103_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp103_od27_s0_boxes rfl pcp103_od27_s0_ok

theorem pcp103_od28_s0_0 :
    pcp103_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_1 :
    pcp103_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_2 :
    pcp103_odBoxOk 28
      ⟨30, 31, 1, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_3 :
    pcp103_odBoxOk 28
      ⟨31, 32, 1, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_4 :
    pcp103_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_5 :
    pcp103_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_6 :
    pcp103_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_7 :
    pcp103_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_8 :
    pcp103_odBoxOk 28
      ⟨36, 38, 1, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_9 :
    pcp103_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_10 :
    pcp103_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_11 :
    pcp103_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_12 :
    pcp103_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od28_s0_13 :
    pcp103_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨30, 31, 1, 18, 9, 1, false⟩,
   ⟨31, 32, 1, 17, 8, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 38, 1, 12, 7, 1, false⟩,
   ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp103_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 28 48 1 48 1 58 2 pcp103_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od28_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od28_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 28
        58 2 48 1) :=
  pcp103_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp103_od28_s0_boxes rfl pcp103_od28_s0_ok

theorem pcp103_od29_s0_0 :
    pcp103_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_1 :
    pcp103_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_2 :
    pcp103_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_3 :
    pcp103_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_4 :
    pcp103_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_5 :
    pcp103_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_6 :
    pcp103_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_7 :
    pcp103_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_8 :
    pcp103_odBoxOk 29
      ⟨135, 137, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_9 :
    pcp103_odBoxOk 29
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_10 :
    pcp103_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_11 :
    pcp103_odBoxOk 29
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_12 :
    pcp103_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_13 :
    pcp103_odBoxOk 29
      ⟨153, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_14 :
    pcp103_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_15 :
    pcp103_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_16 :
    pcp103_odBoxOk 29
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_17 :
    pcp103_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_18 :
    pcp103_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_19 :
    pcp103_odBoxOk 29
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_20 :
    pcp103_odBoxOk 29
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od29_s0_21 :
    pcp103_odBoxOk 29
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 8, 0, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 133, 4, 16, 6, 1, false⟩, ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 5, 1, false⟩,
   ⟨137, 141, 4, 14, 8, 1, false⟩, ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 153, 4, 11, 6, 1, false⟩, ⟨153, 157, 4, 10, 6, 1, false⟩, ⟨157, 161, 4, 9, 6, 1, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp103_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 29 48 1 192 4 60 2 pcp103_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od29_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od29_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 29
        60 2 192 4) :=
  pcp103_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp103_od29_s0_boxes rfl pcp103_od29_s0_ok

theorem pcp103_od30_s0_0 :
    pcp103_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_1 :
    pcp103_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_2 :
    pcp103_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_3 :
    pcp103_odBoxOk 30
      ⟨33, 34, 1, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_4 :
    pcp103_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_5 :
    pcp103_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_6 :
    pcp103_odBoxOk 30
      ⟨36, 38, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_7 :
    pcp103_odBoxOk 30
      ⟨38, 40, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_8 :
    pcp103_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_9 :
    pcp103_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_10 :
    pcp103_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od30_s0_11 :
    pcp103_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 8, 1, false⟩,
   ⟨33, 34, 1, 15, 7, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 9, 1, false⟩, ⟨38, 40, 1, 10, 7, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp103_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 30 48 1 48 1 62 2 pcp103_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od30_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od30_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 30
        62 2 48 1) :=
  pcp103_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp103_od30_s0_boxes rfl pcp103_od30_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
