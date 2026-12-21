/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Odd Continuum Chunk 15 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_od26_s0_0 :
    pcp024_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_1 :
    pcp024_odBoxOk 26
      ⟨110, 111, 4, 21, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_2 :
    pcp024_odBoxOk 26
      ⟨111, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_3 :
    pcp024_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_4 :
    pcp024_odBoxOk 26
      ⟨115, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_5 :
    pcp024_odBoxOk 26
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_6 :
    pcp024_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_7 :
    pcp024_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_8 :
    pcp024_odBoxOk 26
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_9 :
    pcp024_odBoxOk 26
      ⟨125, 127, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_10 :
    pcp024_odBoxOk 26
      ⟨127, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_11 :
    pcp024_odBoxOk 26
      ⟨129, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_12 :
    pcp024_odBoxOk 26
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_13 :
    pcp024_odBoxOk 26
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_14 :
    pcp024_odBoxOk 26
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_15 :
    pcp024_odBoxOk 26
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_16 :
    pcp024_odBoxOk 26
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_17 :
    pcp024_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_18 :
    pcp024_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_19 :
    pcp024_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_20 :
    pcp024_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_21 :
    pcp024_odBoxOk 26
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_22 :
    pcp024_odBoxOk 26
      ⟨171, 175, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_23 :
    pcp024_odBoxOk 26
      ⟨175, 183, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_24 :
    pcp024_odBoxOk 26
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od26_s0_25 :
    pcp024_odBoxOk 26
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨110, 111, 4, 21, 9, 0, false⟩, ⟨111, 113, 4, 21, 7, 1, false⟩,
   ⟨113, 115, 4, 20, 7, 1, false⟩, ⟨115, 117, 4, 20, 8, 0, false⟩, ⟨117, 119, 4, 19, 7, 0, false⟩,
   ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 6, 0, false⟩,
   ⟨125, 127, 4, 17, 5, 0, false⟩, ⟨127, 129, 4, 17, 5, 0, false⟩, ⟨129, 131, 4, 16, 5, 0, false⟩,
   ⟨131, 135, 4, 16, 7, 1, false⟩, ⟨135, 139, 4, 15, 7, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 5, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 4, 0, false⟩, ⟨175, 183, 4, 5, 5, 0, false⟩,
   ⟨366, 375, 8, 3, 3, 0, false⟩, ⟨375, 384, 8, 2, 2, 0, false⟩]
theorem pcp024_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 26 48 1 384 8 54 2 pcp024_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od26_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od26_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 26
        54 2 384 8) :=
  pcp024_oddSeg 26 54 2 (by decide) 384 8 (by decide)
    pcp024_od26_s0_boxes rfl pcp024_od26_s0_ok

theorem pcp024_od27_s0_0 :
    pcp024_odBoxOk 27
      ⟨56, 57, 2, 20, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_1 :
    pcp024_odBoxOk 27
      ⟨114, 115, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_2 :
    pcp024_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_3 :
    pcp024_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_4 :
    pcp024_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_5 :
    pcp024_odBoxOk 27
      ⟨121, 125, 4, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_6 :
    pcp024_odBoxOk 27
      ⟨125, 129, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_7 :
    pcp024_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_8 :
    pcp024_odBoxOk 27
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_9 :
    pcp024_odBoxOk 27
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_10 :
    pcp024_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_11 :
    pcp024_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_12 :
    pcp024_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_13 :
    pcp024_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_14 :
    pcp024_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_15 :
    pcp024_odBoxOk 27
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_16 :
    pcp024_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_17 :
    pcp024_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_18 :
    pcp024_odBoxOk 27
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_19 :
    pcp024_odBoxOk 27
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od27_s0_20 :
    pcp024_odBoxOk 27
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 8, 3, true⟩, ⟨114, 115, 4, 20, 7, 0, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 7, 0, false⟩, ⟨119, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 9, 1, false⟩,
   ⟨125, 129, 4, 17, 8, 0, false⟩, ⟨129, 133, 4, 16, 7, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 1, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp024_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 27 48 1 384 8 56 2 pcp024_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od27_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od27_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 27
        56 2 384 8) :=
  pcp024_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp024_od27_s0_boxes rfl pcp024_od27_s0_ok

theorem pcp024_od28_s0_0 :
    pcp024_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_1 :
    pcp024_odBoxOk 28
      ⟨118, 119, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_2 :
    pcp024_odBoxOk 28
      ⟨119, 121, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_3 :
    pcp024_odBoxOk 28
      ⟨121, 123, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_4 :
    pcp024_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_5 :
    pcp024_odBoxOk 28
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_6 :
    pcp024_odBoxOk 28
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_7 :
    pcp024_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_8 :
    pcp024_odBoxOk 28
      ⟨131, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_9 :
    pcp024_odBoxOk 28
      ⟨133, 135, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_10 :
    pcp024_odBoxOk 28
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_11 :
    pcp024_odBoxOk 28
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_12 :
    pcp024_odBoxOk 28
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_13 :
    pcp024_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_14 :
    pcp024_odBoxOk 28
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_15 :
    pcp024_odBoxOk 28
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_16 :
    pcp024_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_17 :
    pcp024_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_18 :
    pcp024_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_19 :
    pcp024_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_20 :
    pcp024_odBoxOk 28
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_21 :
    pcp024_odBoxOk 28
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od28_s0_22 :
    pcp024_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨118, 119, 4, 19, 7, 0, false⟩, ⟨119, 121, 4, 19, 7, 1, false⟩,
   ⟨121, 123, 4, 18, 8, 0, false⟩, ⟨123, 125, 4, 18, 7, 0, false⟩, ⟨125, 127, 4, 17, 7, 0, false⟩,
   ⟨127, 129, 4, 17, 6, 0, false⟩, ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 5, 0, false⟩,
   ⟨133, 135, 4, 15, 5, 0, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 5, 0, false⟩,
   ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 187, 4, 4, 4, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp024_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 28 48 1 192 4 58 2 pcp024_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od28_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od28_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 28
        58 2 192 4) :=
  pcp024_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp024_od28_s0_boxes rfl pcp024_od28_s0_ok

theorem pcp024_od29_s0_0 :
    pcp024_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_1 :
    pcp024_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_2 :
    pcp024_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_3 :
    pcp024_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_4 :
    pcp024_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_5 :
    pcp024_odBoxOk 29
      ⟨129, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_6 :
    pcp024_odBoxOk 29
      ⟨133, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_7 :
    pcp024_odBoxOk 29
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_8 :
    pcp024_odBoxOk 29
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_9 :
    pcp024_odBoxOk 29
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_10 :
    pcp024_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_11 :
    pcp024_odBoxOk 29
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_12 :
    pcp024_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_13 :
    pcp024_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_14 :
    pcp024_odBoxOk 29
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_15 :
    pcp024_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_16 :
    pcp024_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_17 :
    pcp024_odBoxOk 29
      ⟨177, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od29_s0_18 :
    pcp024_odBoxOk 29
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 8, 3, true⟩, ⟨122, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 8, 0, false⟩,
   ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩, ⟨129, 133, 4, 16, 8, 1, false⟩,
   ⟨133, 137, 4, 15, 7, 0, false⟩, ⟨137, 141, 4, 14, 7, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp024_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 29 48 1 192 4 60 2 pcp024_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od29_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od29_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 29
        60 2 192 4) :=
  pcp024_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp024_od29_s0_boxes rfl pcp024_od29_s0_ok

theorem pcp024_od30_s0_0 :
    pcp024_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_1 :
    pcp024_odBoxOk 30
      ⟨126, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_2 :
    pcp024_odBoxOk 30
      ⟨127, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_3 :
    pcp024_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_4 :
    pcp024_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_5 :
    pcp024_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_6 :
    pcp024_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_7 :
    pcp024_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_8 :
    pcp024_odBoxOk 30
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_9 :
    pcp024_odBoxOk 30
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_10 :
    pcp024_odBoxOk 30
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_11 :
    pcp024_odBoxOk 30
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_12 :
    pcp024_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_13 :
    pcp024_odBoxOk 30
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_14 :
    pcp024_odBoxOk 30
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_15 :
    pcp024_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_16 :
    pcp024_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_17 :
    pcp024_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_18 :
    pcp024_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_19 :
    pcp024_odBoxOk 30
      ⟨181, 189, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od30_s0_20 :
    pcp024_odBoxOk 30
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨126, 127, 4, 17, 7, 0, false⟩, ⟨127, 129, 4, 17, 7, 1, false⟩,
   ⟨129, 131, 4, 16, 7, 0, false⟩, ⟨131, 133, 4, 16, 7, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩,
   ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 8, 1, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 189, 4, 3, 3, 1, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp024_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 30 48 1 192 4 62 2 pcp024_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od30_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od30_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 30
        62 2 192 4) :=
  pcp024_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp024_od30_s0_boxes rfl pcp024_od30_s0_ok

theorem pcp024_od31_s0_0 :
    pcp024_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_1 :
    pcp024_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_2 :
    pcp024_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_3 :
    pcp024_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_4 :
    pcp024_odBoxOk 31
      ⟨135, 139, 4, 15, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_5 :
    pcp024_odBoxOk 31
      ⟨139, 143, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_6 :
    pcp024_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_7 :
    pcp024_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_8 :
    pcp024_odBoxOk 31
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_9 :
    pcp024_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_10 :
    pcp024_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_11 :
    pcp024_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_12 :
    pcp024_odBoxOk 31
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_13 :
    pcp024_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_14 :
    pcp024_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_15 :
    pcp024_odBoxOk 31
      ⟨179, 187, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od31_s0_16 :
    pcp024_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 0, true⟩, ⟨130, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 8, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 9, 1, false⟩, ⟨139, 143, 4, 14, 8, 0, false⟩,
   ⟨143, 147, 4, 13, 7, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 187, 4, 4, 4, 1, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp024_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 31 48 1 192 4 64 2 pcp024_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od31_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od31_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 31
        64 2 192 4) :=
  pcp024_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp024_od31_s0_boxes rfl pcp024_od31_s0_ok

theorem pcp024_od32_s0_0 :
    pcp024_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_1 :
    pcp024_odBoxOk 32
      ⟨67, 68, 2, 15, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_2 :
    pcp024_odBoxOk 32
      ⟨68, 69, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_3 :
    pcp024_odBoxOk 32
      ⟨69, 70, 2, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_4 :
    pcp024_odBoxOk 32
      ⟨70, 71, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_5 :
    pcp024_odBoxOk 32
      ⟨71, 72, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_6 :
    pcp024_odBoxOk 32
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_7 :
    pcp024_odBoxOk 32
      ⟨73, 75, 2, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_8 :
    pcp024_odBoxOk 32
      ⟨75, 77, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_9 :
    pcp024_odBoxOk 32
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_10 :
    pcp024_odBoxOk 32
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_11 :
    pcp024_odBoxOk 32
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_12 :
    pcp024_odBoxOk 32
      ⟨83, 85, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_13 :
    pcp024_odBoxOk 32
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_14 :
    pcp024_odBoxOk 32
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_15 :
    pcp024_odBoxOk 32
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_16 :
    pcp024_odBoxOk 32
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od32_s0_17 :
    pcp024_odBoxOk 32
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨67, 68, 2, 15, 10, 1, false⟩, ⟨68, 69, 2, 14, 7, 0, false⟩,
   ⟨69, 70, 2, 14, 7, 0, false⟩, ⟨70, 71, 2, 13, 6, 0, false⟩, ⟨71, 72, 2, 13, 6, 0, false⟩,
   ⟨72, 73, 2, 12, 6, 0, false⟩, ⟨73, 75, 2, 12, 9, 1, false⟩, ⟨75, 77, 2, 11, 7, 0, false⟩,
   ⟨77, 79, 2, 10, 7, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩,
   ⟨83, 85, 2, 7, 5, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp024_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 32 48 1 96 2 66 2 pcp024_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od32_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od32_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 32
        66 2 96 2) :=
  pcp024_oddSeg 32 66 2 (by decide) 96 2 (by decide)
    pcp024_od32_s0_boxes rfl pcp024_od32_s0_ok

theorem pcp024_od33_s0_0 :
    pcp024_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_1 :
    pcp024_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_2 :
    pcp024_odBoxOk 33
      ⟨139, 141, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_3 :
    pcp024_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_4 :
    pcp024_odBoxOk 33
      ⟨143, 147, 4, 13, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_5 :
    pcp024_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_6 :
    pcp024_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_7 :
    pcp024_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_8 :
    pcp024_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_9 :
    pcp024_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_10 :
    pcp024_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_11 :
    pcp024_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_12 :
    pcp024_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_13 :
    pcp024_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_14 :
    pcp024_odBoxOk 33
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od33_s0_15 :
    pcp024_odBoxOk 33
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 0, true⟩, ⟨138, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 8, 0, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 147, 4, 13, 10, 0, false⟩,
   ⟨147, 151, 4, 12, 7, 0, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 191, 4, 3, 3, 0, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp024_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 33 48 1 192 4 68 2 pcp024_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od33_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 33
        68 2 192 4) :=
  pcp024_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp024_od33_s0_boxes rfl pcp024_od33_s0_ok

theorem pcp024_od34_s0_0 :
    pcp024_odBoxOk 34
      ⟨70, 71, 2, 13, 11, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_1 :
    pcp024_odBoxOk 34
      ⟨71, 72, 2, 13, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_2 :
    pcp024_odBoxOk 34
      ⟨72, 73, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_3 :
    pcp024_odBoxOk 34
      ⟨73, 74, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_4 :
    pcp024_odBoxOk 34
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_5 :
    pcp024_odBoxOk 34
      ⟨75, 76, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_6 :
    pcp024_odBoxOk 34
      ⟨38, 39, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_7 :
    pcp024_odBoxOk 34
      ⟨39, 40, 1, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_8 :
    pcp024_odBoxOk 34
      ⟨40, 41, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_9 :
    pcp024_odBoxOk 34
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_10 :
    pcp024_odBoxOk 34
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_11 :
    pcp024_odBoxOk 34
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_12 :
    pcp024_odBoxOk 34
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_13 :
    pcp024_odBoxOk 34
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_14 :
    pcp024_odBoxOk 34
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od34_s0_15 :
    pcp024_odBoxOk 34
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 11, 0, true⟩, ⟨71, 72, 2, 13, 9, 1, false⟩, ⟨72, 73, 2, 12, 7, 0, false⟩,
   ⟨73, 74, 2, 12, 7, 0, false⟩, ⟨74, 75, 2, 11, 6, 0, false⟩, ⟨75, 76, 2, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 8, 1, false⟩, ⟨39, 40, 1, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 7, 0, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp024_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 34 48 1 48 1 70 2 pcp024_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od34_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od34_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 34
        70 2 48 1) :=
  pcp024_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp024_od34_s0_boxes rfl pcp024_od34_s0_ok

theorem pcp024_od35_s0_0 :
    pcp024_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_1 :
    pcp024_odBoxOk 35
      ⟨73, 74, 2, 12, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_2 :
    pcp024_odBoxOk 35
      ⟨74, 75, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_3 :
    pcp024_odBoxOk 35
      ⟨75, 77, 2, 11, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_4 :
    pcp024_odBoxOk 35
      ⟨77, 79, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_5 :
    pcp024_odBoxOk 35
      ⟨79, 81, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_6 :
    pcp024_odBoxOk 35
      ⟨81, 83, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_7 :
    pcp024_odBoxOk 35
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_8 :
    pcp024_odBoxOk 35
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_9 :
    pcp024_odBoxOk 35
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_10 :
    pcp024_odBoxOk 35
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_11 :
    pcp024_odBoxOk 35
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od35_s0_12 :
    pcp024_odBoxOk 35
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 0, true⟩, ⟨73, 74, 2, 12, 10, 1, false⟩, ⟨74, 75, 2, 11, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 11, 0, false⟩, ⟨77, 79, 2, 10, 7, 0, false⟩, ⟨79, 81, 2, 9, 6, 0, false⟩,
   ⟨81, 83, 2, 8, 6, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp024_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 35 48 1 96 2 72 2 pcp024_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od35_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od35_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 35
        72 2 96 2) :=
  pcp024_oddSeg 35 72 2 (by decide) 96 2 (by decide)
    pcp024_od35_s0_boxes rfl pcp024_od35_s0_ok

theorem pcp024_od36_s0_0 :
    pcp024_odBoxOk 36
      ⟨74, 75, 2, 11, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_1 :
    pcp024_odBoxOk 36
      ⟨75, 76, 2, 11, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_2 :
    pcp024_odBoxOk 36
      ⟨76, 77, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_3 :
    pcp024_odBoxOk 36
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_4 :
    pcp024_odBoxOk 36
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_5 :
    pcp024_odBoxOk 36
      ⟨79, 81, 2, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_6 :
    pcp024_odBoxOk 36
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_7 :
    pcp024_odBoxOk 36
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_8 :
    pcp024_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_9 :
    pcp024_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_10 :
    pcp024_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_11 :
    pcp024_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od36_s0_12 :
    pcp024_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 9, 0, true⟩, ⟨75, 76, 2, 11, 9, 1, false⟩, ⟨76, 77, 2, 10, 7, 0, false⟩,
   ⟨77, 78, 2, 10, 6, 0, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩, ⟨79, 81, 2, 9, 8, 1, false⟩,
   ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 7, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp024_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 36 48 1 96 2 74 2 pcp024_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od36_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od36_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 36
        74 2 96 2) :=
  pcp024_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp024_od36_s0_boxes rfl pcp024_od36_s0_ok

theorem pcp024_od37_s0_0 :
    pcp024_odBoxOk 37
      ⟨76, 77, 2, 10, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_1 :
    pcp024_odBoxOk 37
      ⟨77, 78, 2, 10, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_2 :
    pcp024_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_3 :
    pcp024_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_4 :
    pcp024_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_5 :
    pcp024_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_6 :
    pcp024_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_7 :
    pcp024_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_8 :
    pcp024_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_9 :
    pcp024_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od37_s0_10 :
    pcp024_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 8, 0, true⟩, ⟨77, 78, 2, 10, 10, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 8, 0, false⟩, ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp024_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 37 48 1 96 2 76 2 pcp024_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od37_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 37
        76 2 96 2) :=
  pcp024_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp024_od37_s0_boxes rfl pcp024_od37_s0_ok

theorem pcp024_od38_s0_0 :
    pcp024_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_1 :
    pcp024_odBoxOk 38
      ⟨79, 80, 2, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_2 :
    pcp024_odBoxOk 38
      ⟨80, 81, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_3 :
    pcp024_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_4 :
    pcp024_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_5 :
    pcp024_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_6 :
    pcp024_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_7 :
    pcp024_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_8 :
    pcp024_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_9 :
    pcp024_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od38_s0_10 :
    pcp024_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp024_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 8, 0, true⟩, ⟨79, 80, 2, 9, 8, 1, false⟩, ⟨80, 81, 2, 8, 7, 0, false⟩,
   ⟨81, 82, 2, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 7, 1, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp024_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 38 48 1 48 1 78 2 pcp024_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od38_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od38_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 38
        78 2 48 1) :=
  pcp024_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp024_od38_s0_boxes rfl pcp024_od38_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
