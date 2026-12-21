/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP106Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,1031/2000]x[2793/2000,1397/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp106_od29_s0_0 :
    pcp106_odBoxOk 29
      ⟨60, 61, 2, 18, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_1 :
    pcp106_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_2 :
    pcp106_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_3 :
    pcp106_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_4 :
    pcp106_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_5 :
    pcp106_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_6 :
    pcp106_odBoxOk 29
      ⟨131, 135, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_7 :
    pcp106_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_8 :
    pcp106_odBoxOk 29
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_9 :
    pcp106_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_10 :
    pcp106_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_11 :
    pcp106_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_12 :
    pcp106_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_13 :
    pcp106_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_14 :
    pcp106_odBoxOk 29
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_15 :
    pcp106_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_16 :
    pcp106_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_17 :
    pcp106_odBoxOk 29
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_18 :
    pcp106_odBoxOk 29
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od29_s0_19 :
    pcp106_odBoxOk 29
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 9, 0, true⟩, ⟨122, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 8, 0, false⟩,
   ⟨125, 127, 4, 17, 7, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩, ⟨129, 131, 4, 16, 6, 0, false⟩,
   ⟨131, 135, 4, 16, 8, 0, false⟩, ⟨135, 139, 4, 15, 7, 0, false⟩, ⟨139, 143, 4, 14, 6, 0, false⟩,
   ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 187, 4, 4, 4, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp106_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 29 48 1 192 4 60 2 pcp106_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od29_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od29_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 29
        60 2 192 4) :=
  pcp106_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp106_od29_s0_boxes rfl pcp106_od29_s0_ok

theorem pcp106_od30_s0_0 :
    pcp106_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_1 :
    pcp106_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_2 :
    pcp106_odBoxOk 30
      ⟨127, 129, 4, 17, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_3 :
    pcp106_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_4 :
    pcp106_odBoxOk 30
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_5 :
    pcp106_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_6 :
    pcp106_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_7 :
    pcp106_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_8 :
    pcp106_odBoxOk 30
      ⟨139, 141, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_9 :
    pcp106_odBoxOk 30
      ⟨141, 145, 4, 13, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_10 :
    pcp106_odBoxOk 30
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_11 :
    pcp106_odBoxOk 30
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_12 :
    pcp106_odBoxOk 30
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_13 :
    pcp106_odBoxOk 30
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_14 :
    pcp106_odBoxOk 30
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_15 :
    pcp106_odBoxOk 30
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_16 :
    pcp106_odBoxOk 30
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_17 :
    pcp106_odBoxOk 30
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_18 :
    pcp106_odBoxOk 30
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_19 :
    pcp106_odBoxOk 30
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od30_s0_20 :
    pcp106_odBoxOk 30
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 3, true⟩, ⟨126, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 8, 0, false⟩,
   ⟨129, 131, 4, 16, 7, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩,
   ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 5, 0, false⟩,
   ⟨141, 145, 4, 13, 9, 0, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 189, 4, 3, 3, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp106_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 30 48 1 192 4 62 2 pcp106_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od30_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od30_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 30
        62 2 192 4) :=
  pcp106_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp106_od30_s0_boxes rfl pcp106_od30_s0_ok

theorem pcp106_od31_s0_0 :
    pcp106_odBoxOk 31
      ⟨64, 65, 2, 16, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_1 :
    pcp106_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_2 :
    pcp106_odBoxOk 31
      ⟨131, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_3 :
    pcp106_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_4 :
    pcp106_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_5 :
    pcp106_odBoxOk 31
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_6 :
    pcp106_odBoxOk 31
      ⟨141, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_7 :
    pcp106_odBoxOk 31
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_8 :
    pcp106_odBoxOk 31
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_9 :
    pcp106_odBoxOk 31
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_10 :
    pcp106_odBoxOk 31
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_11 :
    pcp106_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_12 :
    pcp106_odBoxOk 31
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_13 :
    pcp106_odBoxOk 31
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_14 :
    pcp106_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_15 :
    pcp106_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_16 :
    pcp106_odBoxOk 31
      ⟨181, 189, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od31_s0_17 :
    pcp106_odBoxOk 31
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 8, 0, true⟩, ⟨130, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 8, 0, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 8, 1, false⟩,
   ⟨141, 145, 4, 13, 7, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 189, 4, 3, 3, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp106_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 31 48 1 192 4 64 2 pcp106_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od31_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od31_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 31
        64 2 192 4) :=
  pcp106_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp106_od31_s0_boxes rfl pcp106_od31_s0_ok

theorem pcp106_od32_s0_0 :
    pcp106_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_1 :
    pcp106_odBoxOk 32
      ⟨134, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_2 :
    pcp106_odBoxOk 32
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_3 :
    pcp106_odBoxOk 32
      ⟨137, 139, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_4 :
    pcp106_odBoxOk 32
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_5 :
    pcp106_odBoxOk 32
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_6 :
    pcp106_odBoxOk 32
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_7 :
    pcp106_odBoxOk 32
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_8 :
    pcp106_odBoxOk 32
      ⟨147, 151, 4, 12, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_9 :
    pcp106_odBoxOk 32
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_10 :
    pcp106_odBoxOk 32
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_11 :
    pcp106_odBoxOk 32
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_12 :
    pcp106_odBoxOk 32
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_13 :
    pcp106_odBoxOk 32
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_14 :
    pcp106_odBoxOk 32
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_15 :
    pcp106_odBoxOk 32
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_16 :
    pcp106_odBoxOk 32
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_17 :
    pcp106_odBoxOk 32
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od32_s0_18 :
    pcp106_odBoxOk 32
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 0, true⟩, ⟨134, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 7, 0, false⟩,
   ⟨137, 139, 4, 14, 7, 0, false⟩, ⟨139, 141, 4, 14, 6, 0, false⟩, ⟨141, 143, 4, 13, 6, 0, false⟩,
   ⟨143, 145, 4, 13, 6, 0, false⟩, ⟨145, 147, 4, 12, 6, 0, false⟩, ⟨147, 151, 4, 12, 9, 0, false⟩,
   ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp106_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 32 48 1 192 4 66 2 pcp106_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od32_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od32_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 32
        66 2 192 4) :=
  pcp106_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp106_od32_s0_boxes rfl pcp106_od32_s0_ok

theorem pcp106_od33_s0_0 :
    pcp106_odBoxOk 33
      ⟨68, 69, 2, 14, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_1 :
    pcp106_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_2 :
    pcp106_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_3 :
    pcp106_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_4 :
    pcp106_odBoxOk 33
      ⟨143, 147, 4, 13, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_5 :
    pcp106_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_6 :
    pcp106_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_7 :
    pcp106_odBoxOk 33
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_8 :
    pcp106_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_9 :
    pcp106_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_10 :
    pcp106_odBoxOk 33
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_11 :
    pcp106_odBoxOk 33
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_12 :
    pcp106_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_13 :
    pcp106_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_14 :
    pcp106_odBoxOk 33
      ⟨183, 191, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od33_s0_15 :
    pcp106_odBoxOk 33
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 8, 0, true⟩, ⟨138, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 7, 0, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 147, 4, 13, 10, 1, false⟩,
   ⟨147, 151, 4, 12, 7, 0, false⟩, ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 191, 4, 3, 3, 1, false⟩, ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp106_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 33 48 1 192 4 68 2 pcp106_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od33_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 33
        68 2 192 4) :=
  pcp106_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp106_od33_s0_boxes rfl pcp106_od33_s0_ok

theorem pcp106_od34_s0_0 :
    pcp106_odBoxOk 34
      ⟨70, 71, 2, 13, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_1 :
    pcp106_odBoxOk 34
      ⟨142, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_2 :
    pcp106_odBoxOk 34
      ⟨143, 145, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_3 :
    pcp106_odBoxOk 34
      ⟨145, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_4 :
    pcp106_odBoxOk 34
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_5 :
    pcp106_odBoxOk 34
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_6 :
    pcp106_odBoxOk 34
      ⟨151, 155, 4, 11, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_7 :
    pcp106_odBoxOk 34
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_8 :
    pcp106_odBoxOk 34
      ⟨159, 163, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_9 :
    pcp106_odBoxOk 34
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_10 :
    pcp106_odBoxOk 34
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_11 :
    pcp106_odBoxOk 34
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_12 :
    pcp106_odBoxOk 34
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_13 :
    pcp106_odBoxOk 34
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_14 :
    pcp106_odBoxOk 34
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od34_s0_15 :
    pcp106_odBoxOk 34
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 8, 0, true⟩, ⟨142, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 7, 0, false⟩,
   ⟨145, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩, ⟨149, 151, 4, 11, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 9, 1, false⟩, ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 7, 0, false⟩,
   ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp106_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 34 48 1 192 4 70 2 pcp106_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od34_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od34_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 34
        70 2 192 4) :=
  pcp106_oddSeg 34 70 2 (by decide) 192 4 (by decide)
    pcp106_od34_s0_boxes rfl pcp106_od34_s0_ok

theorem pcp106_od35_s0_0 :
    pcp106_odBoxOk 35
      ⟨72, 73, 2, 12, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_1 :
    pcp106_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_2 :
    pcp106_odBoxOk 35
      ⟨147, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_3 :
    pcp106_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_4 :
    pcp106_odBoxOk 35
      ⟨151, 155, 4, 11, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_5 :
    pcp106_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_6 :
    pcp106_odBoxOk 35
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_7 :
    pcp106_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_8 :
    pcp106_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_9 :
    pcp106_odBoxOk 35
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_10 :
    pcp106_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_11 :
    pcp106_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_12 :
    pcp106_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od35_s0_13 :
    pcp106_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 8, 0, true⟩, ⟨146, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 7, 0, false⟩,
   ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 155, 4, 11, 10, 0, false⟩,
   ⟨155, 159, 4, 10, 7, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp106_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 35 48 1 192 4 72 2 pcp106_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od35_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 35
        72 2 192 4) :=
  pcp106_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp106_od35_s0_boxes rfl pcp106_od35_s0_ok

theorem pcp106_od36_s0_0 :
    pcp106_odBoxOk 36
      ⟨74, 75, 2, 11, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_1 :
    pcp106_odBoxOk 36
      ⟨75, 76, 2, 11, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_2 :
    pcp106_odBoxOk 36
      ⟨76, 77, 2, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_3 :
    pcp106_odBoxOk 36
      ⟨77, 78, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_4 :
    pcp106_odBoxOk 36
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_5 :
    pcp106_odBoxOk 36
      ⟨79, 81, 2, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_6 :
    pcp106_odBoxOk 36
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_7 :
    pcp106_odBoxOk 36
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_8 :
    pcp106_odBoxOk 36
      ⟨85, 87, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_9 :
    pcp106_odBoxOk 36
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_10 :
    pcp106_odBoxOk 36
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_11 :
    pcp106_odBoxOk 36
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od36_s0_12 :
    pcp106_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 8, 0, true⟩, ⟨75, 76, 2, 11, 10, 1, false⟩, ⟨76, 77, 2, 10, 7, 0, false⟩,
   ⟨77, 78, 2, 10, 6, 0, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩, ⟨79, 81, 2, 9, 8, 1, false⟩,
   ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩, ⟨85, 87, 2, 6, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp106_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 36 48 1 96 2 74 2 pcp106_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od36_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od36_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 36
        74 2 96 2) :=
  pcp106_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp106_od36_s0_boxes rfl pcp106_od36_s0_ok

theorem pcp106_od37_s0_0 :
    pcp106_odBoxOk 37
      ⟨76, 77, 2, 10, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_1 :
    pcp106_odBoxOk 37
      ⟨77, 78, 2, 10, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_2 :
    pcp106_odBoxOk 37
      ⟨78, 79, 2, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_3 :
    pcp106_odBoxOk 37
      ⟨79, 81, 2, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_4 :
    pcp106_odBoxOk 37
      ⟨81, 83, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_5 :
    pcp106_odBoxOk 37
      ⟨83, 85, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_6 :
    pcp106_odBoxOk 37
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_7 :
    pcp106_odBoxOk 37
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_8 :
    pcp106_odBoxOk 37
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_9 :
    pcp106_odBoxOk 37
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od37_s0_10 :
    pcp106_odBoxOk 37
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 7, 0, true⟩, ⟨77, 78, 2, 10, 10, 1, false⟩, ⟨78, 79, 2, 9, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 8, 1, false⟩, ⟨81, 83, 2, 8, 7, 0, false⟩, ⟨83, 85, 2, 7, 6, 0, false⟩,
   ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp106_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 37 48 1 96 2 76 2 pcp106_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od37_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od37_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 37
        76 2 96 2) :=
  pcp106_oddSeg 37 76 2 (by decide) 96 2 (by decide)
    pcp106_od37_s0_boxes rfl pcp106_od37_s0_ok

theorem pcp106_od38_s0_0 :
    pcp106_odBoxOk 38
      ⟨78, 79, 2, 9, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_1 :
    pcp106_odBoxOk 38
      ⟨79, 80, 2, 9, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_2 :
    pcp106_odBoxOk 38
      ⟨80, 81, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_3 :
    pcp106_odBoxOk 38
      ⟨81, 82, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_4 :
    pcp106_odBoxOk 38
      ⟨41, 42, 1, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_5 :
    pcp106_odBoxOk 38
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_6 :
    pcp106_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_7 :
    pcp106_odBoxOk 38
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_8 :
    pcp106_odBoxOk 38
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_9 :
    pcp106_odBoxOk 38
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od38_s0_10 :
    pcp106_odBoxOk 38
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 7, 0, true⟩, ⟨79, 80, 2, 9, 9, 1, false⟩, ⟨80, 81, 2, 8, 6, 0, false⟩,
   ⟨81, 82, 2, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 7, 1, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp106_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 38 48 1 48 1 78 2 pcp106_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od38_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od38_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 38
        78 2 48 1) :=
  pcp106_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp106_od38_s0_boxes rfl pcp106_od38_s0_ok

theorem pcp106_od39_s0_0 :
    pcp106_odBoxOk 39
      ⟨80, 81, 2, 8, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_1 :
    pcp106_odBoxOk 39
      ⟨81, 82, 2, 8, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_2 :
    pcp106_odBoxOk 39
      ⟨82, 83, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_3 :
    pcp106_odBoxOk 39
      ⟨83, 85, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_4 :
    pcp106_odBoxOk 39
      ⟨85, 87, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_5 :
    pcp106_odBoxOk 39
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_6 :
    pcp106_odBoxOk 39
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_7 :
    pcp106_odBoxOk 39
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od39_s0_8 :
    pcp106_odBoxOk 39
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 7, 0, true⟩, ⟨81, 82, 2, 8, 8, 1, false⟩, ⟨82, 83, 2, 7, 6, 0, false⟩,
   ⟨83, 85, 2, 7, 7, 0, false⟩, ⟨85, 87, 2, 6, 6, 0, false⟩, ⟨87, 89, 2, 5, 5, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp106_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 39 48 1 96 2 80 2 pcp106_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od39_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od39_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 39
        80 2 96 2) :=
  pcp106_oddSeg 39 80 2 (by decide) 96 2 (by decide)
    pcp106_od39_s0_boxes rfl pcp106_od39_s0_ok

theorem pcp106_od40_s0_0 :
    pcp106_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_1 :
    pcp106_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_2 :
    pcp106_odBoxOk 40
      ⟨84, 85, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_3 :
    pcp106_odBoxOk 40
      ⟨85, 86, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_4 :
    pcp106_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_5 :
    pcp106_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_6 :
    pcp106_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_7 :
    pcp106_odBoxOk 40
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od40_s0_8 :
    pcp106_odBoxOk 40
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 7, 1, false⟩, ⟨84, 85, 2, 6, 6, 0, false⟩,
   ⟨85, 86, 2, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp106_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 40 48 1 48 1 82 2 pcp106_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od40_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od40_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 40
        82 2 48 1) :=
  pcp106_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp106_od40_s0_boxes rfl pcp106_od40_s0_ok

theorem pcp106_od41_s0_0 :
    pcp106_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od41_s0_1 :
    pcp106_odBoxOk 41
      ⟨85, 86, 2, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od41_s0_2 :
    pcp106_odBoxOk 41
      ⟨86, 87, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od41_s0_3 :
    pcp106_odBoxOk 41
      ⟨87, 89, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od41_s0_4 :
    pcp106_odBoxOk 41
      ⟨89, 91, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od41_s0_5 :
    pcp106_odBoxOk 41
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od41_s0_6 :
    pcp106_odBoxOk 41
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp106_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨85, 86, 2, 6, 6, 1, false⟩, ⟨86, 87, 2, 5, 5, 0, false⟩,
   ⟨87, 89, 2, 5, 5, 0, false⟩, ⟨89, 91, 2, 4, 4, 0, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp106_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 41 48 1 96 2 84 2 pcp106_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od41_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od41_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 41
        84 2 96 2) :=
  pcp106_oddSeg 41 84 2 (by decide) 96 2 (by decide)
    pcp106_od41_s0_boxes rfl pcp106_od41_s0_ok

theorem pcp106_od42_s0_0 :
    pcp106_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od42_s0_1 :
    pcp106_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od42_s0_2 :
    pcp106_odBoxOk 42
      ⟨88, 89, 2, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od42_s0_3 :
    pcp106_odBoxOk 42
      ⟨89, 91, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od42_s0_4 :
    pcp106_odBoxOk 42
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od42_s0_5 :
    pcp106_odBoxOk 42
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od42_s0_6 :
    pcp106_odBoxOk 42
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 1, false⟩, ⟨88, 89, 2, 4, 4, 0, false⟩,
   ⟨89, 91, 2, 4, 4, 1, false⟩, ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp106_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 42 48 1 192 4 86 2 pcp106_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od42_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od42_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 42
        86 2 192 4) :=
  pcp106_oddSeg 42 86 2 (by decide) 192 4 (by decide)
    pcp106_od42_s0_boxes rfl pcp106_od42_s0_ok

theorem pcp106_od43_s0_0 :
    pcp106_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od43_s0_1 :
    pcp106_odBoxOk 43
      ⟨89, 90, 2, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp106_od43_s0_2 :
    pcp106_odBoxOk 43
      ⟨90, 91, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od43_s0_3 :
    pcp106_odBoxOk 43
      ⟨91, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od43_s0_4 :
    pcp106_odBoxOk 43
      ⟨186, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od43_s0_5 :
    pcp106_odBoxOk 43
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨89, 90, 2, 4, 4, 1, false⟩, ⟨90, 91, 2, 3, 3, 0, false⟩,
   ⟨91, 93, 2, 3, 3, 0, false⟩, ⟨186, 189, 4, 2, 2, 0, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp106_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 43 48 1 192 4 88 2 pcp106_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od43_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 43
        88 2 192 4) :=
  pcp106_oddSeg 43 88 2 (by decide) 192 4 (by decide)
    pcp106_od43_s0_boxes rfl pcp106_od43_s0_ok

theorem pcp106_od44_s0_0 :
    pcp106_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od44_s0_1 :
    pcp106_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od44_s0_2 :
    pcp106_odBoxOk 44
      ⟨92, 93, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od44_s0_3 :
    pcp106_odBoxOk 44
      ⟨93, 95, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od44_s0_4 :
    pcp106_odBoxOk 44
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨92, 93, 2, 2, 2, 0, false⟩,
   ⟨93, 95, 2, 2, 2, 0, false⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp106_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 44 48 1 96 2 90 2 pcp106_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od44_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od44_s0_4 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od44_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 44
        90 2 96 2) :=
  pcp106_oddSeg 44 90 2 (by decide) 96 2 (by decide)
    pcp106_od44_s0_boxes rfl pcp106_od44_s0_ok

theorem pcp106_od45_s0_0 :
    pcp106_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od45_s0_1 :
    pcp106_odBoxOk 45
      ⟨93, 94, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp106_od45_s0_2 :
    pcp106_odBoxOk 45
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨93, 94, 2, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp106_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 45 48 1 48 1 92 2 pcp106_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od45_s0_2 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od45_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 45
        92 2 48 1) :=
  pcp106_oddSeg 45 92 2 (by decide) 48 1 (by decide)
    pcp106_od45_s0_boxes rfl pcp106_od45_s0_ok

theorem pcp106_od46_s0_0 :
    pcp106_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp106_od46_s0_1 :
    pcp106_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp106_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp106_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp106_pPos pcp106_pNeg pcp106_pPosCol pcp106_pNegCol
      1030 1031 2793 2794 2000 46 48 1 96 2 94 2 pcp106_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp106_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp106_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp106_od46_s0 :
    OnRect 1030 1031 2793 2794 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp106_alpha 48 1 46
        94 2 96 2) :=
  pcp106_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp106_od46_s0_boxes rfl pcp106_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
