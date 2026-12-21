/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Odd Continuum Chunk 18 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_od27_s0_0 :
    pcp007_odBoxOk 27
      ⟨56, 57, 2, 20, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_1 :
    pcp007_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_2 :
    pcp007_odBoxOk 27
      ⟨115, 117, 4, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_3 :
    pcp007_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_4 :
    pcp007_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_5 :
    pcp007_odBoxOk 27
      ⟨121, 123, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_6 :
    pcp007_odBoxOk 27
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_7 :
    pcp007_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_8 :
    pcp007_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_9 :
    pcp007_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_10 :
    pcp007_odBoxOk 27
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_11 :
    pcp007_odBoxOk 27
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_12 :
    pcp007_odBoxOk 27
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_13 :
    pcp007_odBoxOk 27
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_14 :
    pcp007_odBoxOk 27
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_15 :
    pcp007_odBoxOk 27
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_16 :
    pcp007_odBoxOk 27
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_17 :
    pcp007_odBoxOk 27
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_18 :
    pcp007_odBoxOk 27
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_19 :
    pcp007_odBoxOk 27
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_20 :
    pcp007_odBoxOk 27
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_21 :
    pcp007_odBoxOk 27
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_22 :
    pcp007_odBoxOk 27
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_23 :
    pcp007_odBoxOk 27
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_24 :
    pcp007_odBoxOk 27
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od27_s0_25 :
    pcp007_odBoxOk 27
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 9, 4, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 9, 1, false⟩,
   ⟨117, 119, 4, 19, 7, 1, false⟩, ⟨119, 121, 4, 19, 7, 1, false⟩, ⟨121, 123, 4, 18, 8, 0, false⟩,
   ⟨123, 125, 4, 18, 7, 0, false⟩, ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩,
   ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 7, 0, false⟩,
   ⟨147, 151, 4, 12, 7, 0, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 27 48 1 192 4 56 2 pcp007_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od27_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od27_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 27
        56 2 192 4) :=
  pcp007_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp007_od27_s0_boxes rfl pcp007_od27_s0_ok

theorem pcp007_od28_s0_0 :
    pcp007_odBoxOk 28
      ⟨116, 117, 4, 19, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_1 :
    pcp007_odBoxOk 28
      ⟨117, 119, 4, 19, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_2 :
    pcp007_odBoxOk 28
      ⟨119, 121, 4, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_3 :
    pcp007_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_4 :
    pcp007_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_5 :
    pcp007_odBoxOk 28
      ⟨125, 127, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_6 :
    pcp007_odBoxOk 28
      ⟨127, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_7 :
    pcp007_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_8 :
    pcp007_odBoxOk 28
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_9 :
    pcp007_odBoxOk 28
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_10 :
    pcp007_odBoxOk 28
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_11 :
    pcp007_odBoxOk 28
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_12 :
    pcp007_odBoxOk 28
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_13 :
    pcp007_odBoxOk 28
      ⟨141, 143, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_14 :
    pcp007_odBoxOk 28
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_15 :
    pcp007_odBoxOk 28
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_16 :
    pcp007_odBoxOk 28
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_17 :
    pcp007_odBoxOk 28
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_18 :
    pcp007_odBoxOk 28
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_19 :
    pcp007_odBoxOk 28
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_20 :
    pcp007_odBoxOk 28
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_21 :
    pcp007_odBoxOk 28
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_22 :
    pcp007_odBoxOk 28
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_23 :
    pcp007_odBoxOk 28
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_24 :
    pcp007_odBoxOk 28
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od28_s0_25 :
    pcp007_odBoxOk 28
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od28_s0_boxes : List OddFastBox :=
  [⟨116, 117, 4, 19, 7, 1, true⟩, ⟨117, 119, 4, 19, 9, 4, true⟩, ⟨119, 121, 4, 19, 9, 1, false⟩,
   ⟨121, 123, 4, 18, 7, 1, false⟩, ⟨123, 125, 4, 18, 7, 1, false⟩, ⟨125, 127, 4, 17, 7, 1, false⟩,
   ⟨127, 129, 4, 17, 7, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩, ⟨131, 133, 4, 16, 7, 0, false⟩,
   ⟨133, 135, 4, 15, 7, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩,
   ⟨139, 141, 4, 14, 6, 0, false⟩, ⟨141, 143, 4, 13, 5, 0, false⟩, ⟨143, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 7, 1, false⟩, ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 28 48 1 192 4 116 4 pcp007_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od28_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od28_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 28
        116 4 192 4) :=
  pcp007_oddSeg 28 116 4 (by decide) 192 4 (by decide)
    pcp007_od28_s0_boxes rfl pcp007_od28_s0_ok

theorem pcp007_od29_s0_0 :
    pcp007_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_1 :
    pcp007_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_2 :
    pcp007_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_3 :
    pcp007_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_4 :
    pcp007_odBoxOk 29
      ⟨127, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_5 :
    pcp007_odBoxOk 29
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_6 :
    pcp007_odBoxOk 29
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_7 :
    pcp007_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_8 :
    pcp007_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_9 :
    pcp007_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_10 :
    pcp007_odBoxOk 29
      ⟨139, 143, 4, 14, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_11 :
    pcp007_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_12 :
    pcp007_odBoxOk 29
      ⟨147, 151, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_13 :
    pcp007_odBoxOk 29
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_14 :
    pcp007_odBoxOk 29
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_15 :
    pcp007_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_16 :
    pcp007_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_17 :
    pcp007_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_18 :
    pcp007_odBoxOk 29
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_19 :
    pcp007_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_20 :
    pcp007_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_21 :
    pcp007_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od29_s0_22 :
    pcp007_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 8, 4, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 8, 1, false⟩,
   ⟨125, 127, 4, 17, 7, 1, false⟩, ⟨127, 129, 4, 17, 7, 1, false⟩, ⟨129, 131, 4, 16, 7, 0, false⟩,
   ⟨131, 133, 4, 16, 7, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 143, 4, 14, 9, 1, false⟩, ⟨143, 147, 4, 13, 7, 1, false⟩,
   ⟨147, 151, 4, 12, 8, 0, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 7, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 29 48 1 192 4 60 2 pcp007_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od29_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od29_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 29
        60 2 192 4) :=
  pcp007_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp007_od29_s0_boxes rfl pcp007_od29_s0_ok

theorem pcp007_od30_s0_0 :
    pcp007_odBoxOk 30
      ⟨62, 63, 2, 17, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_1 :
    pcp007_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_2 :
    pcp007_odBoxOk 30
      ⟨127, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_3 :
    pcp007_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_4 :
    pcp007_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_5 :
    pcp007_odBoxOk 30
      ⟨133, 135, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_6 :
    pcp007_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_7 :
    pcp007_odBoxOk 30
      ⟨137, 139, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_8 :
    pcp007_odBoxOk 30
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_9 :
    pcp007_odBoxOk 30
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_10 :
    pcp007_odBoxOk 30
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_11 :
    pcp007_odBoxOk 30
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_12 :
    pcp007_odBoxOk 30
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_13 :
    pcp007_odBoxOk 30
      ⟨149, 151, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_14 :
    pcp007_odBoxOk 30
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_15 :
    pcp007_odBoxOk 30
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_16 :
    pcp007_odBoxOk 30
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_17 :
    pcp007_odBoxOk 30
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_18 :
    pcp007_odBoxOk 30
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_19 :
    pcp007_odBoxOk 30
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_20 :
    pcp007_odBoxOk 30
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_21 :
    pcp007_odBoxOk 30
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_22 :
    pcp007_odBoxOk 30
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od30_s0_23 :
    pcp007_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 9, 4, true⟩, ⟨126, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 8, 1, false⟩,
   ⟨129, 131, 4, 16, 7, 1, false⟩, ⟨131, 133, 4, 16, 7, 1, false⟩, ⟨133, 135, 4, 15, 7, 1, false⟩,
   ⟨135, 137, 4, 15, 6, 1, false⟩, ⟨137, 139, 4, 14, 8, 0, false⟩, ⟨139, 141, 4, 14, 7, 0, false⟩,
   ⟨141, 143, 4, 13, 7, 0, false⟩, ⟨143, 145, 4, 13, 6, 0, false⟩, ⟨145, 147, 4, 12, 6, 0, false⟩,
   ⟨147, 149, 4, 12, 6, 0, false⟩, ⟨149, 151, 4, 11, 5, 0, false⟩, ⟨151, 155, 4, 11, 7, 1, false⟩,
   ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp007_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 30 48 1 192 4 62 2 pcp007_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od30_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od30_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 30
        62 2 192 4) :=
  pcp007_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp007_od30_s0_boxes rfl pcp007_od30_s0_ok

theorem pcp007_od31_s0_0 :
    pcp007_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_1 :
    pcp007_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_2 :
    pcp007_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_3 :
    pcp007_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_4 :
    pcp007_odBoxOk 31
      ⟨135, 137, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_5 :
    pcp007_odBoxOk 31
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_6 :
    pcp007_odBoxOk 31
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_7 :
    pcp007_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_8 :
    pcp007_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_9 :
    pcp007_odBoxOk 31
      ⟨145, 149, 4, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_10 :
    pcp007_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_11 :
    pcp007_odBoxOk 31
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_12 :
    pcp007_odBoxOk 31
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_13 :
    pcp007_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_14 :
    pcp007_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_15 :
    pcp007_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_16 :
    pcp007_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_17 :
    pcp007_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_18 :
    pcp007_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_19 :
    pcp007_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od31_s0_20 :
    pcp007_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 4, true⟩, ⟨130, 131, 4, 16, 6, 1, false⟩, ⟨131, 133, 4, 16, 8, 1, false⟩,
   ⟨133, 135, 4, 15, 7, 1, false⟩, ⟨135, 137, 4, 15, 8, 0, false⟩, ⟨137, 139, 4, 14, 7, 0, false⟩,
   ⟨139, 141, 4, 14, 7, 0, false⟩, ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 9, 1, false⟩, ⟨149, 153, 4, 11, 7, 1, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩,
   ⟨157, 161, 4, 9, 7, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp007_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 31 48 1 384 8 64 2 pcp007_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od31_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od31_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 31
        64 2 384 8) :=
  pcp007_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp007_od31_s0_boxes rfl pcp007_od31_s0_ok

theorem pcp007_od32_s0_0 :
    pcp007_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_1 :
    pcp007_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_2 :
    pcp007_odBoxOk 32
      ⟨135, 137, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_3 :
    pcp007_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_4 :
    pcp007_odBoxOk 32
      ⟨139, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_5 :
    pcp007_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_6 :
    pcp007_odBoxOk 32
      ⟨143, 145, 4, 13, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_7 :
    pcp007_odBoxOk 32
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_8 :
    pcp007_odBoxOk 32
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_9 :
    pcp007_odBoxOk 32
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_10 :
    pcp007_odBoxOk 32
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_11 :
    pcp007_odBoxOk 32
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_12 :
    pcp007_odBoxOk 32
      ⟨155, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_13 :
    pcp007_odBoxOk 32
      ⟨157, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_14 :
    pcp007_odBoxOk 32
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_15 :
    pcp007_odBoxOk 32
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_16 :
    pcp007_odBoxOk 32
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_17 :
    pcp007_odBoxOk 32
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_18 :
    pcp007_odBoxOk 32
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_19 :
    pcp007_odBoxOk 32
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_20 :
    pcp007_odBoxOk 32
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od32_s0_21 :
    pcp007_odBoxOk 32
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp007_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 4, true⟩, ⟨134, 135, 4, 15, 6, 1, false⟩, ⟨135, 137, 4, 15, 8, 1, false⟩,
   ⟨137, 139, 4, 14, 7, 1, false⟩, ⟨139, 141, 4, 14, 7, 1, false⟩, ⟨141, 143, 4, 13, 6, 1, false⟩,
   ⟨143, 145, 4, 13, 11, 0, false⟩, ⟨145, 147, 4, 12, 7, 0, false⟩,
   ⟨147, 149, 4, 12, 7, 0, false⟩, ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 155, 4, 10, 6, 0, false⟩, ⟨155, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 7, 1, false⟩,
   ⟨161, 165, 4, 8, 7, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp007_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 32 48 1 384 8 66 2 pcp007_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od32_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od32_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 32
        66 2 384 8) :=
  pcp007_oddSeg 32 66 2 (by decide) 384 8 (by decide)
    pcp007_od32_s0_boxes rfl pcp007_od32_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
