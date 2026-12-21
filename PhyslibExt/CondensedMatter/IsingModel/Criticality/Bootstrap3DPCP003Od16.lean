/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP003Core

/-!
# Parent Odd Continuum Chunk 16 for `[517/1000,5177/10000]x[1399/1000,6997/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp003_od28_s0_0 :
    pcp003_odBoxOk 28
      ⟨58, 59, 2, 19, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_1 :
    pcp003_odBoxOk 28
      ⟨118, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_2 :
    pcp003_odBoxOk 28
      ⟨119, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_3 :
    pcp003_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_4 :
    pcp003_odBoxOk 28
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_5 :
    pcp003_odBoxOk 28
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_6 :
    pcp003_odBoxOk 28
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_7 :
    pcp003_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_8 :
    pcp003_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_9 :
    pcp003_odBoxOk 28
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_10 :
    pcp003_odBoxOk 28
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_11 :
    pcp003_odBoxOk 28
      ⟨137, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_12 :
    pcp003_odBoxOk 28
      ⟨139, 143, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_13 :
    pcp003_odBoxOk 28
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_14 :
    pcp003_odBoxOk 28
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_15 :
    pcp003_odBoxOk 28
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_16 :
    pcp003_odBoxOk 28
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_17 :
    pcp003_odBoxOk 28
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_18 :
    pcp003_odBoxOk 28
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_19 :
    pcp003_odBoxOk 28
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_20 :
    pcp003_odBoxOk 28
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_21 :
    pcp003_odBoxOk 28
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_22 :
    pcp003_odBoxOk 28
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_23 :
    pcp003_odBoxOk 28
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od28_s0_24 :
    pcp003_odBoxOk 28
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 10, 4, true⟩, ⟨118, 119, 4, 19, 8, 0, false⟩, ⟨119, 121, 4, 19, 8, 1, false⟩,
   ⟨121, 123, 4, 18, 7, 1, false⟩, ⟨123, 125, 4, 18, 8, 0, false⟩, ⟨125, 127, 4, 17, 7, 0, false⟩,
   ⟨127, 129, 4, 17, 7, 0, false⟩, ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 5, 0, false⟩,
   ⟨139, 143, 4, 14, 8, 1, false⟩, ⟨143, 147, 4, 13, 7, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 28 48 1 192 4 58 2 pcp003_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od28_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od28_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 28
        58 2 192 4) :=
  pcp003_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp003_od28_s0_boxes rfl pcp003_od28_s0_ok

theorem pcp003_od29_s0_0 :
    pcp003_odBoxOk 29
      ⟨60, 61, 2, 18, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_1 :
    pcp003_odBoxOk 29
      ⟨122, 123, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_2 :
    pcp003_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_3 :
    pcp003_odBoxOk 29
      ⟨125, 127, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_4 :
    pcp003_odBoxOk 29
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_5 :
    pcp003_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_6 :
    pcp003_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_7 :
    pcp003_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_8 :
    pcp003_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_9 :
    pcp003_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_10 :
    pcp003_odBoxOk 29
      ⟨139, 143, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_11 :
    pcp003_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_12 :
    pcp003_odBoxOk 29
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_13 :
    pcp003_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_14 :
    pcp003_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_15 :
    pcp003_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_16 :
    pcp003_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_17 :
    pcp003_odBoxOk 29
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_18 :
    pcp003_odBoxOk 29
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_19 :
    pcp003_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_20 :
    pcp003_odBoxOk 29
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_21 :
    pcp003_odBoxOk 29
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od29_s0_22 :
    pcp003_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 8, 4, true⟩, ⟨122, 123, 4, 18, 8, 0, false⟩, ⟨123, 125, 4, 18, 8, 1, false⟩,
   ⟨125, 127, 4, 17, 8, 0, false⟩, ⟨127, 129, 4, 17, 7, 0, false⟩, ⟨129, 131, 4, 16, 6, 0, false⟩,
   ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 143, 4, 14, 8, 1, false⟩, ⟨143, 147, 4, 13, 7, 0, false⟩,
   ⟨147, 151, 4, 12, 7, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 29 48 1 192 4 60 2 pcp003_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od29_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od29_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 29
        60 2 192 4) :=
  pcp003_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp003_od29_s0_boxes rfl pcp003_od29_s0_ok

theorem pcp003_od30_s0_0 :
    pcp003_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_1 :
    pcp003_odBoxOk 30
      ⟨126, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_2 :
    pcp003_odBoxOk 30
      ⟨127, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_3 :
    pcp003_odBoxOk 30
      ⟨129, 131, 4, 16, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_4 :
    pcp003_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_5 :
    pcp003_odBoxOk 30
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_6 :
    pcp003_odBoxOk 30
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_7 :
    pcp003_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_8 :
    pcp003_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_9 :
    pcp003_odBoxOk 30
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_10 :
    pcp003_odBoxOk 30
      ⟨143, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_11 :
    pcp003_odBoxOk 30
      ⟨145, 149, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_12 :
    pcp003_odBoxOk 30
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_13 :
    pcp003_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_14 :
    pcp003_odBoxOk 30
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_15 :
    pcp003_odBoxOk 30
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_16 :
    pcp003_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_17 :
    pcp003_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_18 :
    pcp003_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_19 :
    pcp003_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_20 :
    pcp003_odBoxOk 30
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od30_s0_21 :
    pcp003_odBoxOk 30
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 4, true⟩, ⟨126, 127, 4, 17, 7, 0, false⟩, ⟨127, 129, 4, 17, 8, 1, false⟩,
   ⟨129, 131, 4, 16, 9, 0, false⟩, ⟨131, 133, 4, 16, 7, 0, false⟩, ⟨133, 135, 4, 15, 7, 0, false⟩,
   ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 8, 1, false⟩,
   ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 30 48 1 192 4 62 2 pcp003_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od30_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od30_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 30
        62 2 192 4) :=
  pcp003_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp003_od30_s0_boxes rfl pcp003_od30_s0_ok

theorem pcp003_od31_s0_0 :
    pcp003_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_1 :
    pcp003_odBoxOk 31
      ⟨130, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_2 :
    pcp003_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_3 :
    pcp003_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_4 :
    pcp003_odBoxOk 31
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_5 :
    pcp003_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_6 :
    pcp003_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_7 :
    pcp003_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_8 :
    pcp003_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_9 :
    pcp003_odBoxOk 31
      ⟨145, 149, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_10 :
    pcp003_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_11 :
    pcp003_odBoxOk 31
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_12 :
    pcp003_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_13 :
    pcp003_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_14 :
    pcp003_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_15 :
    pcp003_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_16 :
    pcp003_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_17 :
    pcp003_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_18 :
    pcp003_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_19 :
    pcp003_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od31_s0_20 :
    pcp003_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp003_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 4, true⟩, ⟨130, 131, 4, 16, 7, 0, false⟩, ⟨131, 133, 4, 16, 8, 1, false⟩,
   ⟨133, 135, 4, 15, 7, 0, false⟩, ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩,
   ⟨139, 141, 4, 14, 6, 0, false⟩, ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 8, 1, false⟩, ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩,
   ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp003_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 31 48 1 384 8 64 2 pcp003_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od31_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od31_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 31
        64 2 384 8) :=
  pcp003_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp003_od31_s0_boxes rfl pcp003_od31_s0_ok

theorem pcp003_od32_s0_0 :
    pcp003_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_1 :
    pcp003_odBoxOk 32
      ⟨134, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_2 :
    pcp003_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_3 :
    pcp003_odBoxOk 32
      ⟨137, 139, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_4 :
    pcp003_odBoxOk 32
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_5 :
    pcp003_odBoxOk 32
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_6 :
    pcp003_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_7 :
    pcp003_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_8 :
    pcp003_odBoxOk 32
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_9 :
    pcp003_odBoxOk 32
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_10 :
    pcp003_odBoxOk 32
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_11 :
    pcp003_odBoxOk 32
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_12 :
    pcp003_odBoxOk 32
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_13 :
    pcp003_odBoxOk 32
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_14 :
    pcp003_odBoxOk 32
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_15 :
    pcp003_odBoxOk 32
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_16 :
    pcp003_odBoxOk 32
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_17 :
    pcp003_odBoxOk 32
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_18 :
    pcp003_odBoxOk 32
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od32_s0_19 :
    pcp003_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 4, true⟩, ⟨134, 135, 4, 15, 7, 0, false⟩, ⟨135, 137, 4, 15, 7, 1, false⟩,
   ⟨137, 139, 4, 14, 8, 0, false⟩, ⟨139, 141, 4, 14, 7, 0, false⟩, ⟨141, 143, 4, 13, 7, 0, false⟩,
   ⟨143, 145, 4, 13, 6, 0, false⟩, ⟨145, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩, ⟨155, 159, 4, 10, 7, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 32 48 1 192 4 66 2 pcp003_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od32_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od32_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 32
        66 2 192 4) :=
  pcp003_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp003_od32_s0_boxes rfl pcp003_od32_s0_ok

theorem pcp003_od33_s0_0 :
    pcp003_odBoxOk 33
      ⟨68, 69, 2, 14, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_1 :
    pcp003_odBoxOk 33
      ⟨138, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_2 :
    pcp003_odBoxOk 33
      ⟨139, 141, 4, 14, 14, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_3 :
    pcp003_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_4 :
    pcp003_odBoxOk 33
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_5 :
    pcp003_odBoxOk 33
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_6 :
    pcp003_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_7 :
    pcp003_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_8 :
    pcp003_odBoxOk 33
      ⟨151, 155, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_9 :
    pcp003_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_10 :
    pcp003_odBoxOk 33
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_11 :
    pcp003_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_12 :
    pcp003_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_13 :
    pcp003_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_14 :
    pcp003_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_15 :
    pcp003_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_16 :
    pcp003_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od33_s0_17 :
    pcp003_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 10, 1, true⟩, ⟨138, 139, 4, 14, 7, 0, false⟩, ⟨139, 141, 4, 14, 14, 0, false⟩,
   ⟨141, 143, 4, 13, 7, 0, false⟩, ⟨143, 145, 4, 13, 7, 0, false⟩, ⟨145, 147, 4, 12, 6, 0, false⟩,
   ⟨147, 149, 4, 12, 6, 0, false⟩, ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 155, 4, 11, 8, 1, false⟩,
   ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 7, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 33 48 1 192 4 68 2 pcp003_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od33_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od33_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 33
        68 2 192 4) :=
  pcp003_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp003_od33_s0_boxes rfl pcp003_od33_s0_ok

theorem pcp003_od34_s0_0 :
    pcp003_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_1 :
    pcp003_odBoxOk 34
      ⟨142, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_2 :
    pcp003_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_3 :
    pcp003_odBoxOk 34
      ⟨145, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_4 :
    pcp003_odBoxOk 34
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_5 :
    pcp003_odBoxOk 34
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_6 :
    pcp003_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_7 :
    pcp003_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_8 :
    pcp003_odBoxOk 34
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_9 :
    pcp003_odBoxOk 34
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_10 :
    pcp003_odBoxOk 34
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_11 :
    pcp003_odBoxOk 34
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_12 :
    pcp003_odBoxOk 34
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_13 :
    pcp003_odBoxOk 34
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_14 :
    pcp003_odBoxOk 34
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_15 :
    pcp003_odBoxOk 34
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_16 :
    pcp003_odBoxOk 34
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od34_s0_17 :
    pcp003_odBoxOk 34
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp003_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 4, true⟩, ⟨142, 143, 4, 13, 7, 0, false⟩, ⟨143, 145, 4, 13, 7, 1, false⟩,
   ⟨145, 147, 4, 12, 7, 0, false⟩, ⟨147, 149, 4, 12, 7, 0, false⟩, ⟨149, 151, 4, 11, 7, 0, false⟩,
   ⟨151, 153, 4, 11, 6, 0, false⟩, ⟨153, 155, 4, 10, 6, 0, false⟩, ⟨155, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 8, 1, false⟩, ⟨161, 165, 4, 8, 7, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp003_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 34 48 1 384 8 70 2 pcp003_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od34_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od34_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 34
        70 2 384 8) :=
  pcp003_oddSeg 34 70 2 (by decide) 384 8 (by decide)
    pcp003_od34_s0_boxes rfl pcp003_od34_s0_ok

theorem pcp003_od35_s0_0 :
    pcp003_odBoxOk 35
      ⟨72, 73, 2, 12, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_1 :
    pcp003_odBoxOk 35
      ⟨146, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_2 :
    pcp003_odBoxOk 35
      ⟨147, 149, 4, 12, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_3 :
    pcp003_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_4 :
    pcp003_odBoxOk 35
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_5 :
    pcp003_odBoxOk 35
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_6 :
    pcp003_odBoxOk 35
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_7 :
    pcp003_odBoxOk 35
      ⟨157, 161, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_8 :
    pcp003_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_9 :
    pcp003_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_10 :
    pcp003_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_11 :
    pcp003_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_12 :
    pcp003_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_13 :
    pcp003_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_14 :
    pcp003_odBoxOk 35
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od35_s0_15 :
    pcp003_odBoxOk 35
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp003_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 9, 1, true⟩, ⟨146, 147, 4, 12, 7, 0, false⟩, ⟨147, 149, 4, 12, 9, 0, false⟩,
   ⟨149, 151, 4, 11, 7, 0, false⟩, ⟨151, 153, 4, 11, 6, 0, false⟩, ⟨153, 155, 4, 10, 6, 0, false⟩,
   ⟨155, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 8, 1, false⟩, ⟨161, 165, 4, 8, 7, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp003_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 35 48 1 384 8 72 2 pcp003_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od35_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od35_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 35
        72 2 384 8) :=
  pcp003_oddSeg 35 72 2 (by decide) 384 8 (by decide)
    pcp003_od35_s0_boxes rfl pcp003_od35_s0_ok

theorem pcp003_od36_s0_0 :
    pcp003_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_1 :
    pcp003_odBoxOk 36
      ⟨150, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_2 :
    pcp003_odBoxOk 36
      ⟨151, 153, 4, 11, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_3 :
    pcp003_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_4 :
    pcp003_odBoxOk 36
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_5 :
    pcp003_odBoxOk 36
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_6 :
    pcp003_odBoxOk 36
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_7 :
    pcp003_odBoxOk 36
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_8 :
    pcp003_odBoxOk 36
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_9 :
    pcp003_odBoxOk 36
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_10 :
    pcp003_odBoxOk 36
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_11 :
    pcp003_odBoxOk 36
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_12 :
    pcp003_odBoxOk 36
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_13 :
    pcp003_odBoxOk 36
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od36_s0_14 :
    pcp003_odBoxOk 36
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨150, 151, 4, 11, 7, 0, false⟩, ⟨151, 153, 4, 11, 9, 0, false⟩,
   ⟨153, 155, 4, 10, 7, 0, false⟩, ⟨155, 157, 4, 10, 7, 0, false⟩, ⟨157, 159, 4, 9, 6, 0, false⟩,
   ⟨159, 161, 4, 9, 6, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩, ⟨163, 167, 4, 8, 8, 1, false⟩,
   ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 36 48 1 192 4 74 2 pcp003_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od36_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od36_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 36
        74 2 192 4) :=
  pcp003_oddSeg 36 74 2 (by decide) 192 4 (by decide)
    pcp003_od36_s0_boxes rfl pcp003_od36_s0_ok

theorem pcp003_od37_s0_0 :
    pcp003_odBoxOk 37
      ⟨76, 77, 2, 10, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_1 :
    pcp003_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_2 :
    pcp003_odBoxOk 37
      ⟨155, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_3 :
    pcp003_odBoxOk 37
      ⟨157, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_4 :
    pcp003_odBoxOk 37
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_5 :
    pcp003_odBoxOk 37
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_6 :
    pcp003_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_7 :
    pcp003_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_8 :
    pcp003_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_9 :
    pcp003_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_10 :
    pcp003_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_11 :
    pcp003_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od37_s0_12 :
    pcp003_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp003_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 9, 0, true⟩, ⟨154, 155, 4, 10, 6, 0, false⟩, ⟨155, 157, 4, 10, 8, 0, false⟩,
   ⟨157, 159, 4, 9, 7, 0, false⟩, ⟨159, 161, 4, 9, 6, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 8, 1, false⟩, ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp003_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 37 48 1 192 4 76 2 pcp003_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od37_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od37_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 37
        76 2 192 4) :=
  pcp003_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp003_od37_s0_boxes rfl pcp003_od37_s0_ok

theorem pcp003_od38_s0_0 :
    pcp003_odBoxOk 38
      ⟨78, 79, 2, 9, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_1 :
    pcp003_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_2 :
    pcp003_odBoxOk 38
      ⟨80, 81, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_3 :
    pcp003_odBoxOk 38
      ⟨81, 82, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_4 :
    pcp003_odBoxOk 38
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_5 :
    pcp003_odBoxOk 38
      ⟨83, 84, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_6 :
    pcp003_odBoxOk 38
      ⟨84, 85, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_7 :
    pcp003_odBoxOk 38
      ⟨85, 87, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_8 :
    pcp003_odBoxOk 38
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_9 :
    pcp003_odBoxOk 38
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_10 :
    pcp003_odBoxOk 38
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_11 :
    pcp003_odBoxOk 38
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od38_s0_12 :
    pcp003_odBoxOk 38
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp003_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 9, 1, true⟩, ⟨79, 80, 2, 9, 9, 1, false⟩, ⟨80, 81, 2, 8, 7, 0, false⟩,
   ⟨81, 82, 2, 8, 7, 0, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩, ⟨83, 84, 2, 7, 6, 0, false⟩,
   ⟨84, 85, 2, 6, 5, 0, false⟩, ⟨85, 87, 2, 6, 6, 1, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp003_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 38 48 1 192 4 78 2 pcp003_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od38_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od38_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 38
        78 2 192 4) :=
  pcp003_oddSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp003_od38_s0_boxes rfl pcp003_od38_s0_ok

theorem pcp003_od39_s0_0 :
    pcp003_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_1 :
    pcp003_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_2 :
    pcp003_odBoxOk 39
      ⟨163, 165, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_3 :
    pcp003_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_4 :
    pcp003_odBoxOk 39
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_5 :
    pcp003_odBoxOk 39
      ⟨169, 173, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_6 :
    pcp003_odBoxOk 39
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_7 :
    pcp003_odBoxOk 39
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_8 :
    pcp003_odBoxOk 39
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_9 :
    pcp003_odBoxOk 39
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp003_od39_s0_10 :
    pcp003_odBoxOk 39
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp003_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 0, true⟩, ⟨162, 163, 4, 8, 6, 0, false⟩, ⟨163, 165, 4, 8, 8, 0, false⟩,
   ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 1, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp003_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp003_pPos pcp003_pNeg pcp003_pPosCol pcp003_pNegCol
      5170 5177 13990 13994 10000 39 48 1 384 8 80 2 pcp003_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp003_od39_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp003_od39_s0 :
    OnRect 5170 5177 13990 13994 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp003_alpha 48 1 39
        80 2 384 8) :=
  pcp003_oddSeg 39 80 2 (by decide) 384 8 (by decide)
    pcp003_od39_s0_boxes rfl pcp003_od39_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
