/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP087Core

/-!
# Parent Odd Continuum Chunk 15 for `[64/125,1027/2000]x[87/64,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp087_od27_s0_0 :
    pcp087_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_1 :
    pcp087_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_2 :
    pcp087_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_3 :
    pcp087_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_4 :
    pcp087_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_5 :
    pcp087_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_6 :
    pcp087_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_7 :
    pcp087_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_8 :
    pcp087_odBoxOk 27
      ⟨127, 129, 4, 17, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_9 :
    pcp087_odBoxOk 27
      ⟨129, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_10 :
    pcp087_odBoxOk 27
      ⟨131, 133, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_11 :
    pcp087_odBoxOk 27
      ⟨133, 137, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_12 :
    pcp087_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_13 :
    pcp087_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_14 :
    pcp087_odBoxOk 27
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_15 :
    pcp087_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_16 :
    pcp087_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_17 :
    pcp087_odBoxOk 27
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_18 :
    pcp087_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_19 :
    pcp087_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_20 :
    pcp087_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_21 :
    pcp087_odBoxOk 27
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_22 :
    pcp087_odBoxOk 27
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od27_s0_23 :
    pcp087_odBoxOk 27
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 5, 1, false⟩,
   ⟨129, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 5, 1, false⟩, ⟨133, 137, 4, 15, 8, 1, false⟩,
   ⟨137, 141, 4, 14, 7, 1, false⟩, ⟨141, 145, 4, 13, 6, 1, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩,
   ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩,
   ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩, ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp087_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 27 48 1 384 8 56 2 pcp087_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od27_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od27_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 27
        56 2 384 8) :=
  pcp087_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp087_od27_s0_boxes rfl pcp087_od27_s0_ok

theorem pcp087_od28_s0_0 :
    pcp087_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_1 :
    pcp087_odBoxOk 28
      ⟨59, 60, 2, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_2 :
    pcp087_odBoxOk 28
      ⟨30, 31, 1, 18, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_3 :
    pcp087_odBoxOk 28
      ⟨31, 32, 1, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_4 :
    pcp087_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_5 :
    pcp087_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_6 :
    pcp087_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_7 :
    pcp087_odBoxOk 28
      ⟨35, 37, 1, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_8 :
    pcp087_odBoxOk 28
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_9 :
    pcp087_odBoxOk 28
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_10 :
    pcp087_odBoxOk 28
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_11 :
    pcp087_odBoxOk 28
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od28_s0_12 :
    pcp087_odBoxOk 28
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp087_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 7, 1, false⟩, ⟨30, 31, 1, 18, 9, 1, false⟩,
   ⟨31, 32, 1, 17, 7, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 8, 0, false⟩, ⟨37, 39, 1, 11, 6, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp087_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 28 48 1 48 1 58 2 pcp087_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od28_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od28_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 28
        58 2 48 1) :=
  pcp087_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp087_od28_s0_boxes rfl pcp087_od28_s0_ok

theorem pcp087_od29_s0_0 :
    pcp087_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_1 :
    pcp087_odBoxOk 29
      ⟨122, 123, 4, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_2 :
    pcp087_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_3 :
    pcp087_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_4 :
    pcp087_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_5 :
    pcp087_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_6 :
    pcp087_odBoxOk 29
      ⟨131, 133, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_7 :
    pcp087_odBoxOk 29
      ⟨133, 135, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_8 :
    pcp087_odBoxOk 29
      ⟨135, 137, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_9 :
    pcp087_odBoxOk 29
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_10 :
    pcp087_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_11 :
    pcp087_odBoxOk 29
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_12 :
    pcp087_odBoxOk 29
      ⟨149, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_13 :
    pcp087_odBoxOk 29
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_14 :
    pcp087_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_15 :
    pcp087_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_16 :
    pcp087_odBoxOk 29
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_17 :
    pcp087_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_18 :
    pcp087_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_19 :
    pcp087_odBoxOk 29
      ⟨177, 185, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od29_s0_20 :
    pcp087_odBoxOk 29
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨122, 123, 4, 18, 5, 1, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 133, 4, 16, 5, 1, false⟩, ⟨133, 135, 4, 15, 5, 1, false⟩, ⟨135, 137, 4, 15, 5, 1, false⟩,
   ⟨137, 141, 4, 14, 8, 1, false⟩, ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 153, 4, 11, 6, 1, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 185, 4, 4, 4, 1, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp087_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 29 48 1 192 4 60 2 pcp087_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od29_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od29_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 29
        60 2 192 4) :=
  pcp087_oddSeg 29 60 2 (by decide) 192 4 (by decide)
    pcp087_od29_s0_boxes rfl pcp087_od29_s0_ok

theorem pcp087_od30_s0_0 :
    pcp087_odBoxOk 30
      ⟨62, 63, 2, 17, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_1 :
    pcp087_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_2 :
    pcp087_odBoxOk 30
      ⟨32, 33, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_3 :
    pcp087_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_4 :
    pcp087_odBoxOk 30
      ⟨34, 35, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_5 :
    pcp087_odBoxOk 30
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_6 :
    pcp087_odBoxOk 30
      ⟨36, 38, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_7 :
    pcp087_odBoxOk 30
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_8 :
    pcp087_odBoxOk 30
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_9 :
    pcp087_odBoxOk 30
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_10 :
    pcp087_odBoxOk 30
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od30_s0_11 :
    pcp087_odBoxOk 30
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 7, 4, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 8, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 6, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 38, 1, 12, 8, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp087_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 30 48 1 48 1 62 2 pcp087_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od30_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od30_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 30
        62 2 48 1) :=
  pcp087_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp087_od30_s0_boxes rfl pcp087_od30_s0_ok

theorem pcp087_od31_s0_0 :
    pcp087_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_1 :
    pcp087_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_2 :
    pcp087_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_3 :
    pcp087_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_4 :
    pcp087_odBoxOk 31
      ⟨135, 139, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_5 :
    pcp087_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_6 :
    pcp087_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_7 :
    pcp087_odBoxOk 31
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_8 :
    pcp087_odBoxOk 31
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_9 :
    pcp087_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_10 :
    pcp087_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_11 :
    pcp087_odBoxOk 31
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_12 :
    pcp087_odBoxOk 31
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_13 :
    pcp087_odBoxOk 31
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_14 :
    pcp087_odBoxOk 31
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_15 :
    pcp087_odBoxOk 31
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_16 :
    pcp087_odBoxOk 31
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od31_s0_17 :
    pcp087_odBoxOk 31
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨130, 131, 4, 16, 5, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 1, false⟩, ⟨135, 139, 4, 15, 8, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩, ⟨151, 155, 4, 11, 7, 1, false⟩,
   ⟨155, 159, 4, 10, 6, 1, false⟩, ⟨159, 163, 4, 9, 6, 1, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩,
   ⟨167, 171, 4, 7, 6, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp087_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 31 48 1 192 4 64 2 pcp087_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od31_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od31_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 31
        64 2 192 4) :=
  pcp087_oddSeg 31 64 2 (by decide) 192 4 (by decide)
    pcp087_od31_s0_boxes rfl pcp087_od31_s0_ok

theorem pcp087_od32_s0_0 :
    pcp087_odBoxOk 32
      ⟨66, 67, 2, 15, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_1 :
    pcp087_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_2 :
    pcp087_odBoxOk 32
      ⟨34, 35, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_3 :
    pcp087_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_4 :
    pcp087_odBoxOk 32
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_5 :
    pcp087_odBoxOk 32
      ⟨37, 39, 1, 11, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_6 :
    pcp087_odBoxOk 32
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_7 :
    pcp087_odBoxOk 32
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_8 :
    pcp087_odBoxOk 32
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od32_s0_9 :
    pcp087_odBoxOk 32
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp087_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 8, 3, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 7, 1, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 39, 1, 11, 9, 0, false⟩,
   ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩,
   ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp087_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 32 48 1 48 1 66 2 pcp087_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od32_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od32_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 32
        66 2 48 1) :=
  pcp087_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp087_od32_s0_boxes rfl pcp087_od32_s0_ok

theorem pcp087_od33_s0_0 :
    pcp087_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_1 :
    pcp087_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_2 :
    pcp087_odBoxOk 33
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_3 :
    pcp087_odBoxOk 33
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_4 :
    pcp087_odBoxOk 33
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_5 :
    pcp087_odBoxOk 33
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_6 :
    pcp087_odBoxOk 33
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_7 :
    pcp087_odBoxOk 33
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_8 :
    pcp087_odBoxOk 33
      ⟨159, 163, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_9 :
    pcp087_odBoxOk 33
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_10 :
    pcp087_odBoxOk 33
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_11 :
    pcp087_odBoxOk 33
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_12 :
    pcp087_odBoxOk 33
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_13 :
    pcp087_odBoxOk 33
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_14 :
    pcp087_odBoxOk 33
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od33_s0_15 :
    pcp087_odBoxOk 33
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨138, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 7, 0, false⟩, ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩, ⟨159, 163, 4, 9, 6, 1, false⟩,
   ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp087_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 33 48 1 192 4 68 2 pcp087_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od33_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od33_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 33
        68 2 192 4) :=
  pcp087_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp087_od33_s0_boxes rfl pcp087_od33_s0_ok

theorem pcp087_od34_s0_0 :
    pcp087_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_1 :
    pcp087_odBoxOk 34
      ⟨71, 72, 2, 13, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_2 :
    pcp087_odBoxOk 34
      ⟨36, 37, 1, 12, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_3 :
    pcp087_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_4 :
    pcp087_odBoxOk 34
      ⟨38, 40, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_5 :
    pcp087_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_6 :
    pcp087_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_7 :
    pcp087_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od34_s0_8 :
    pcp087_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 3, true⟩, ⟨71, 72, 2, 13, 10, 0, false⟩, ⟨36, 37, 1, 12, 9, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 9, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp087_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 34 48 1 48 1 70 2 pcp087_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od34_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 34
        70 2 48 1) :=
  pcp087_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp087_od34_s0_boxes rfl pcp087_od34_s0_ok

theorem pcp087_od35_s0_0 :
    pcp087_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_1 :
    pcp087_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_2 :
    pcp087_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_3 :
    pcp087_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_4 :
    pcp087_odBoxOk 35
      ⟨151, 155, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_5 :
    pcp087_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_6 :
    pcp087_odBoxOk 35
      ⟨159, 163, 4, 9, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_7 :
    pcp087_odBoxOk 35
      ⟨163, 167, 4, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_8 :
    pcp087_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_9 :
    pcp087_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_10 :
    pcp087_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_11 :
    pcp087_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_12 :
    pcp087_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od35_s0_13 :
    pcp087_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨146, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 6, 1, false⟩,
   ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 155, 4, 11, 7, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 6, 1, false⟩, ⟨163, 167, 4, 8, 6, 1, false⟩, ⟨167, 171, 4, 7, 6, 1, false⟩,
   ⟨171, 175, 4, 6, 6, 1, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp087_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 35 48 1 192 4 72 2 pcp087_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od35_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 35
        72 2 192 4) :=
  pcp087_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp087_od35_s0_boxes rfl pcp087_od35_s0_ok

theorem pcp087_od36_s0_0 :
    pcp087_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_1 :
    pcp087_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_2 :
    pcp087_odBoxOk 36
      ⟨38, 39, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_3 :
    pcp087_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_4 :
    pcp087_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_5 :
    pcp087_odBoxOk 36
      ⟨42, 44, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_6 :
    pcp087_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od36_s0_7 :
    pcp087_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 3, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 8, 0, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 42, 1, 8, 7, 0, false⟩, ⟨42, 44, 1, 6, 6, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp087_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 36 48 1 48 1 74 2 pcp087_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od36_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 36
        74 2 48 1) :=
  pcp087_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp087_od36_s0_boxes rfl pcp087_od36_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
