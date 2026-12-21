/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP049Core

/-!
# Parent Odd Continuum Chunk 17 for `[517/1000,5177/10000]x[6993/5000,13991/10000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp049_od29_s0_0 :
    pcp049_odBoxOk 29
      ⟨60, 61, 2, 18, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_1 :
    pcp049_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_2 :
    pcp049_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_3 :
    pcp049_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_4 :
    pcp049_odBoxOk 29
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_5 :
    pcp049_odBoxOk 29
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_6 :
    pcp049_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_7 :
    pcp049_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_8 :
    pcp049_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_9 :
    pcp049_odBoxOk 29
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_10 :
    pcp049_odBoxOk 29
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_11 :
    pcp049_odBoxOk 29
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_12 :
    pcp049_odBoxOk 29
      ⟨145, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_13 :
    pcp049_odBoxOk 29
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_14 :
    pcp049_odBoxOk 29
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_15 :
    pcp049_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_16 :
    pcp049_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_17 :
    pcp049_odBoxOk 29
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_18 :
    pcp049_odBoxOk 29
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_19 :
    pcp049_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_20 :
    pcp049_odBoxOk 29
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_21 :
    pcp049_odBoxOk 29
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_22 :
    pcp049_odBoxOk 29
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od29_s0_23 :
    pcp049_odBoxOk 29
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp049_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 10, 4, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 8, 1, false⟩,
   ⟨125, 127, 4, 17, 7, 1, false⟩, ⟨127, 129, 4, 17, 7, 0, false⟩, ⟨129, 131, 4, 16, 7, 0, false⟩,
   ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 8, 1, false⟩,
   ⟨145, 149, 4, 12, 8, 0, false⟩, ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩,
   ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp049_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 29 48 1 384 8 60 2 pcp049_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od29_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od29_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 29
        60 2 384 8) :=
  pcp049_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp049_od29_s0_boxes rfl pcp049_od29_s0_ok

theorem pcp049_od30_s0_0 :
    pcp049_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_1 :
    pcp049_odBoxOk 30
      ⟨126, 127, 4, 17, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_2 :
    pcp049_odBoxOk 30
      ⟨127, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_3 :
    pcp049_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_4 :
    pcp049_odBoxOk 30
      ⟨131, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_5 :
    pcp049_odBoxOk 30
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_6 :
    pcp049_odBoxOk 30
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_7 :
    pcp049_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_8 :
    pcp049_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_9 :
    pcp049_odBoxOk 30
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_10 :
    pcp049_odBoxOk 30
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_11 :
    pcp049_odBoxOk 30
      ⟨145, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_12 :
    pcp049_odBoxOk 30
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_13 :
    pcp049_odBoxOk 30
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_14 :
    pcp049_odBoxOk 30
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_15 :
    pcp049_odBoxOk 30
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_16 :
    pcp049_odBoxOk 30
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_17 :
    pcp049_odBoxOk 30
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_18 :
    pcp049_odBoxOk 30
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_19 :
    pcp049_odBoxOk 30
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_20 :
    pcp049_odBoxOk 30
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_21 :
    pcp049_odBoxOk 30
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od30_s0_22 :
    pcp049_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 4, true⟩, ⟨126, 127, 4, 17, 11, 0, false⟩, ⟨127, 129, 4, 17, 8, 1, false⟩,
   ⟨129, 131, 4, 16, 7, 1, false⟩, ⟨131, 133, 4, 16, 8, 0, false⟩, ⟨133, 135, 4, 15, 7, 0, false⟩,
   ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 6, 0, false⟩, ⟨145, 147, 4, 12, 5, 0, false⟩,
   ⟨147, 151, 4, 12, 7, 1, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 30 48 1 192 4 62 2 pcp049_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od30_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od30_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 30
        62 2 192 4) :=
  pcp049_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp049_od30_s0_boxes rfl pcp049_od30_s0_ok

theorem pcp049_od31_s0_0 :
    pcp049_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_1 :
    pcp049_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_2 :
    pcp049_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_3 :
    pcp049_odBoxOk 31
      ⟨133, 135, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_4 :
    pcp049_odBoxOk 31
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_5 :
    pcp049_odBoxOk 31
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_6 :
    pcp049_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_7 :
    pcp049_odBoxOk 31
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_8 :
    pcp049_odBoxOk 31
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_9 :
    pcp049_odBoxOk 31
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_10 :
    pcp049_odBoxOk 31
      ⟨147, 151, 4, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_11 :
    pcp049_odBoxOk 31
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_12 :
    pcp049_odBoxOk 31
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_13 :
    pcp049_odBoxOk 31
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_14 :
    pcp049_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_15 :
    pcp049_odBoxOk 31
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_16 :
    pcp049_odBoxOk 31
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_17 :
    pcp049_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_18 :
    pcp049_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_19 :
    pcp049_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od31_s0_20 :
    pcp049_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 4, true⟩, ⟨130, 131, 4, 16, 6, 1, false⟩, ⟨131, 133, 4, 16, 8, 1, false⟩,
   ⟨133, 135, 4, 15, 8, 0, false⟩, ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 139, 4, 14, 7, 0, false⟩,
   ⟨139, 141, 4, 14, 6, 0, false⟩, ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 147, 4, 12, 6, 0, false⟩, ⟨147, 151, 4, 12, 8, 1, false⟩, ⟨151, 155, 4, 11, 8, 0, false⟩,
   ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 7, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 31 48 1 192 4 64 2 pcp049_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od31_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od31_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 31
        64 2 192 4) :=
  pcp049_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp049_od31_s0_boxes rfl pcp049_od31_s0_ok

theorem pcp049_od32_s0_0 :
    pcp049_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_1 :
    pcp049_odBoxOk 32
      ⟨134, 135, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_2 :
    pcp049_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_3 :
    pcp049_odBoxOk 32
      ⟨137, 139, 4, 14, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_4 :
    pcp049_odBoxOk 32
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_5 :
    pcp049_odBoxOk 32
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_6 :
    pcp049_odBoxOk 32
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_7 :
    pcp049_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_8 :
    pcp049_odBoxOk 32
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_9 :
    pcp049_odBoxOk 32
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_10 :
    pcp049_odBoxOk 32
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_11 :
    pcp049_odBoxOk 32
      ⟨153, 157, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_12 :
    pcp049_odBoxOk 32
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_13 :
    pcp049_odBoxOk 32
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_14 :
    pcp049_odBoxOk 32
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_15 :
    pcp049_odBoxOk 32
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_16 :
    pcp049_odBoxOk 32
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_17 :
    pcp049_odBoxOk 32
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_18 :
    pcp049_odBoxOk 32
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od32_s0_19 :
    pcp049_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 4, true⟩, ⟨134, 135, 4, 15, 8, 0, false⟩, ⟨135, 137, 4, 15, 7, 1, false⟩,
   ⟨137, 139, 4, 14, 9, 0, false⟩, ⟨139, 141, 4, 14, 7, 0, false⟩, ⟨141, 143, 4, 13, 7, 0, false⟩,
   ⟨143, 145, 4, 13, 7, 0, false⟩, ⟨145, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 7, 1, false⟩,
   ⟨157, 161, 4, 9, 7, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 32 48 1 192 4 66 2 pcp049_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od32_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od32_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 32
        66 2 192 4) :=
  pcp049_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp049_od32_s0_boxes rfl pcp049_od32_s0_ok

theorem pcp049_od33_s0_0 :
    pcp049_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_1 :
    pcp049_odBoxOk 33
      ⟨138, 139, 4, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_2 :
    pcp049_odBoxOk 33
      ⟨139, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_3 :
    pcp049_odBoxOk 33
      ⟨141, 143, 4, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_4 :
    pcp049_odBoxOk 33
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_5 :
    pcp049_odBoxOk 33
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_6 :
    pcp049_odBoxOk 33
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_7 :
    pcp049_odBoxOk 33
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_8 :
    pcp049_odBoxOk 33
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_9 :
    pcp049_odBoxOk 33
      ⟨153, 157, 4, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_10 :
    pcp049_odBoxOk 33
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_11 :
    pcp049_odBoxOk 33
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_12 :
    pcp049_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_13 :
    pcp049_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_14 :
    pcp049_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_15 :
    pcp049_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_16 :
    pcp049_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_17 :
    pcp049_odBoxOk 33
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od33_s0_18 :
    pcp049_odBoxOk 33
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp049_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 4, true⟩, ⟨138, 139, 4, 14, 8, 0, false⟩, ⟨139, 141, 4, 14, 8, 1, false⟩,
   ⟨141, 143, 4, 13, 8, 0, false⟩, ⟨143, 145, 4, 13, 7, 0, false⟩, ⟨145, 147, 4, 12, 6, 0, false⟩,
   ⟨147, 149, 4, 12, 6, 0, false⟩, ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 8, 1, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩, ⟨161, 165, 4, 8, 7, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp049_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 33 48 1 384 8 68 2 pcp049_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od33_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od33_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 33
        68 2 384 8) :=
  pcp049_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp049_od33_s0_boxes rfl pcp049_od33_s0_ok

theorem pcp049_od34_s0_0 :
    pcp049_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_1 :
    pcp049_odBoxOk 34
      ⟨142, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_2 :
    pcp049_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_3 :
    pcp049_odBoxOk 34
      ⟨145, 147, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_4 :
    pcp049_odBoxOk 34
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_5 :
    pcp049_odBoxOk 34
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_6 :
    pcp049_odBoxOk 34
      ⟨151, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_7 :
    pcp049_odBoxOk 34
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_8 :
    pcp049_odBoxOk 34
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_9 :
    pcp049_odBoxOk 34
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_10 :
    pcp049_odBoxOk 34
      ⟨159, 163, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_11 :
    pcp049_odBoxOk 34
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_12 :
    pcp049_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_13 :
    pcp049_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_14 :
    pcp049_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_15 :
    pcp049_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_16 :
    pcp049_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od34_s0_17 :
    pcp049_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 4, true⟩, ⟨142, 143, 4, 13, 7, 0, false⟩, ⟨143, 145, 4, 13, 7, 1, false⟩,
   ⟨145, 147, 4, 12, 8, 0, false⟩, ⟨147, 149, 4, 12, 7, 0, false⟩, ⟨149, 151, 4, 11, 7, 0, false⟩,
   ⟨151, 153, 4, 11, 6, 0, false⟩, ⟨153, 155, 4, 10, 6, 0, false⟩, ⟨155, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 163, 4, 9, 7, 1, false⟩, ⟨163, 167, 4, 8, 7, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 34 48 1 192 4 70 2 pcp049_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od34_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od34_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 34
        70 2 192 4) :=
  pcp049_oddSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp049_od34_s0_boxes rfl pcp049_od34_s0_ok

theorem pcp049_od35_s0_0 :
    pcp049_odBoxOk 35
      ⟨72, 73, 2, 12, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_1 :
    pcp049_odBoxOk 35
      ⟨146, 147, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_2 :
    pcp049_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_3 :
    pcp049_odBoxOk 35
      ⟨149, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_4 :
    pcp049_odBoxOk 35
      ⟨151, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_5 :
    pcp049_odBoxOk 35
      ⟨153, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_6 :
    pcp049_odBoxOk 35
      ⟨155, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_7 :
    pcp049_odBoxOk 35
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_8 :
    pcp049_odBoxOk 35
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_9 :
    pcp049_odBoxOk 35
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_10 :
    pcp049_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_11 :
    pcp049_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_12 :
    pcp049_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_13 :
    pcp049_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_14 :
    pcp049_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od35_s0_15 :
    pcp049_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 10, 1, true⟩, ⟨146, 147, 4, 12, 7, 0, false⟩, ⟨147, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 151, 4, 11, 7, 0, false⟩, ⟨151, 153, 4, 11, 7, 0, false⟩, ⟨153, 155, 4, 10, 6, 0, false⟩,
   ⟨155, 157, 4, 10, 6, 0, false⟩, ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 163, 4, 9, 8, 1, false⟩,
   ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 35 48 1 192 4 72 2 pcp049_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od35_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od35_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 35
        72 2 192 4) :=
  pcp049_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp049_od35_s0_boxes rfl pcp049_od35_s0_ok

theorem pcp049_od36_s0_0 :
    pcp049_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_1 :
    pcp049_odBoxOk 36
      ⟨150, 151, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_2 :
    pcp049_odBoxOk 36
      ⟨151, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_3 :
    pcp049_odBoxOk 36
      ⟨153, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_4 :
    pcp049_odBoxOk 36
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_5 :
    pcp049_odBoxOk 36
      ⟨157, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_6 :
    pcp049_odBoxOk 36
      ⟨159, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_7 :
    pcp049_odBoxOk 36
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_8 :
    pcp049_odBoxOk 36
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_9 :
    pcp049_odBoxOk 36
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_10 :
    pcp049_odBoxOk 36
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_11 :
    pcp049_odBoxOk 36
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_12 :
    pcp049_odBoxOk 36
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_13 :
    pcp049_odBoxOk 36
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_14 :
    pcp049_odBoxOk 36
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od36_s0_15 :
    pcp049_odBoxOk 36
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp049_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 4, true⟩, ⟨150, 151, 4, 11, 7, 0, false⟩, ⟨151, 153, 4, 11, 7, 1, false⟩,
   ⟨153, 155, 4, 10, 7, 0, false⟩, ⟨155, 157, 4, 10, 7, 0, false⟩, ⟨157, 159, 4, 9, 7, 0, false⟩,
   ⟨159, 161, 4, 9, 6, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩, ⟨163, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 7, 1, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩,
   ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp049_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 36 48 1 384 8 74 2 pcp049_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od36_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od36_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 36
        74 2 384 8) :=
  pcp049_oddSeg 36 74 2 (by decide) 384 8 (by decide)
    pcp049_od36_s0_boxes rfl pcp049_od36_s0_ok

theorem pcp049_od37_s0_0 :
    pcp049_odBoxOk 37
      ⟨76, 77, 2, 10, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_1 :
    pcp049_odBoxOk 37
      ⟨154, 155, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_2 :
    pcp049_odBoxOk 37
      ⟨155, 157, 4, 10, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_3 :
    pcp049_odBoxOk 37
      ⟨157, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_4 :
    pcp049_odBoxOk 37
      ⟨159, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_5 :
    pcp049_odBoxOk 37
      ⟨161, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_6 :
    pcp049_odBoxOk 37
      ⟨163, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_7 :
    pcp049_odBoxOk 37
      ⟨165, 169, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_8 :
    pcp049_odBoxOk 37
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_9 :
    pcp049_odBoxOk 37
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_10 :
    pcp049_odBoxOk 37
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_11 :
    pcp049_odBoxOk 37
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_12 :
    pcp049_odBoxOk 37
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od37_s0_13 :
    pcp049_odBoxOk 37
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp049_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 9, 1, true⟩, ⟨154, 155, 4, 10, 7, 0, false⟩, ⟨155, 157, 4, 10, 10, 0, false⟩,
   ⟨157, 159, 4, 9, 7, 0, false⟩, ⟨159, 161, 4, 9, 7, 0, false⟩, ⟨161, 163, 4, 8, 6, 0, false⟩,
   ⟨163, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 7, 1, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp049_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 37 48 1 384 8 76 2 pcp049_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od37_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od37_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 37
        76 2 384 8) :=
  pcp049_oddSeg 37 76 2 (by decide) 384 8 (by decide)
    pcp049_od37_s0_boxes rfl pcp049_od37_s0_ok

theorem pcp049_od38_s0_0 :
    pcp049_odBoxOk 38
      ⟨78, 79, 2, 9, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_1 :
    pcp049_odBoxOk 38
      ⟨158, 159, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_2 :
    pcp049_odBoxOk 38
      ⟨159, 161, 4, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_3 :
    pcp049_odBoxOk 38
      ⟨161, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_4 :
    pcp049_odBoxOk 38
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_5 :
    pcp049_odBoxOk 38
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_6 :
    pcp049_odBoxOk 38
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_7 :
    pcp049_odBoxOk 38
      ⟨169, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_8 :
    pcp049_odBoxOk 38
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_9 :
    pcp049_odBoxOk 38
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_10 :
    pcp049_odBoxOk 38
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_11 :
    pcp049_odBoxOk 38
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od38_s0_12 :
    pcp049_odBoxOk 38
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 9, 1, true⟩, ⟨158, 159, 4, 9, 7, 0, false⟩, ⟨159, 161, 4, 9, 7, 1, false⟩,
   ⟨161, 163, 4, 8, 7, 0, false⟩, ⟨163, 165, 4, 8, 7, 0, false⟩, ⟨165, 167, 4, 7, 6, 0, false⟩,
   ⟨167, 169, 4, 7, 6, 0, false⟩, ⟨169, 171, 4, 6, 5, 0, false⟩, ⟨171, 175, 4, 6, 6, 1, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 38 48 1 192 4 78 2 pcp049_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od38_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od38_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 38
        78 2 192 4) :=
  pcp049_oddSeg 38 78 2 (by decide) 192 4 (by decide)
    pcp049_od38_s0_boxes rfl pcp049_od38_s0_ok

theorem pcp049_od39_s0_0 :
    pcp049_odBoxOk 39
      ⟨80, 81, 2, 8, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_1 :
    pcp049_odBoxOk 39
      ⟨162, 163, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_2 :
    pcp049_odBoxOk 39
      ⟨163, 165, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_3 :
    pcp049_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_4 :
    pcp049_odBoxOk 39
      ⟨167, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_5 :
    pcp049_odBoxOk 39
      ⟨169, 171, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_6 :
    pcp049_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_7 :
    pcp049_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_8 :
    pcp049_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_9 :
    pcp049_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp049_od39_s0_10 :
    pcp049_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp049_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 8, 1, true⟩, ⟨162, 163, 4, 8, 7, 0, false⟩, ⟨163, 165, 4, 8, 8, 0, false⟩,
   ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 169, 4, 7, 6, 0, false⟩, ⟨169, 171, 4, 6, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp049_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp049_pPos pcp049_pNeg pcp049_pPosCol pcp049_pNegCol
      5170 5177 13986 13991 10000 39 48 1 192 4 80 2 pcp049_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp049_od39_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp049_od39_s0 :
    OnRect 5170 5177 13986 13991 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp049_alpha 48 1 39
        80 2 192 4) :=
  pcp049_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp049_od39_s0_boxes rfl pcp049_od39_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
