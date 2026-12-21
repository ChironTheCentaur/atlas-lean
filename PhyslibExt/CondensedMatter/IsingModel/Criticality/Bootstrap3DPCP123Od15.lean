/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP123Core

/-!
# Parent Odd Continuum Chunk 15 for `[103/200,129/250]x[2201/1600,4407/3200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp123_od27_s0_0 :
    pcp123_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_1 :
    pcp123_odBoxOk 27
      ⟨114, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_2 :
    pcp123_odBoxOk 27
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_3 :
    pcp123_odBoxOk 27
      ⟨117, 119, 4, 19, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_4 :
    pcp123_odBoxOk 27
      ⟨119, 121, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_5 :
    pcp123_odBoxOk 27
      ⟨121, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_6 :
    pcp123_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_7 :
    pcp123_odBoxOk 27
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_8 :
    pcp123_odBoxOk 27
      ⟨127, 129, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_9 :
    pcp123_odBoxOk 27
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_10 :
    pcp123_odBoxOk 27
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_11 :
    pcp123_odBoxOk 27
      ⟨133, 137, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_12 :
    pcp123_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_13 :
    pcp123_odBoxOk 27
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_14 :
    pcp123_odBoxOk 27
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_15 :
    pcp123_odBoxOk 27
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_16 :
    pcp123_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_17 :
    pcp123_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_18 :
    pcp123_odBoxOk 27
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_19 :
    pcp123_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_20 :
    pcp123_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_21 :
    pcp123_odBoxOk 27
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_22 :
    pcp123_odBoxOk 27
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_23 :
    pcp123_odBoxOk 27
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_24 :
    pcp123_odBoxOk 27
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od27_s0_25 :
    pcp123_odBoxOk 27
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨114, 115, 4, 20, 6, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 8, 0, false⟩, ⟨119, 121, 4, 19, 7, 0, false⟩, ⟨121, 123, 4, 18, 7, 0, false⟩,
   ⟨123, 125, 4, 18, 6, 0, false⟩, ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 129, 4, 17, 6, 0, false⟩,
   ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 8, 1, false⟩,
   ⟨137, 141, 4, 14, 7, 1, false⟩, ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩,
   ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp123_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 27 48 1 384 8 56 2 pcp123_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od27_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od27_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 27
        56 2 384 8) :=
  pcp123_oddSeg 27 56 2 (by decide) 384 8 (by decide)
    pcp123_od27_s0_boxes rfl pcp123_od27_s0_ok

theorem pcp123_od28_s0_0 :
    pcp123_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_1 :
    pcp123_odBoxOk 28
      ⟨59, 60, 2, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_2 :
    pcp123_odBoxOk 28
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_3 :
    pcp123_odBoxOk 28
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_4 :
    pcp123_odBoxOk 28
      ⟨31, 32, 1, 17, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_5 :
    pcp123_odBoxOk 28
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_6 :
    pcp123_odBoxOk 28
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_7 :
    pcp123_odBoxOk 28
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_8 :
    pcp123_odBoxOk 28
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_9 :
    pcp123_odBoxOk 28
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_10 :
    pcp123_odBoxOk 28
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_11 :
    pcp123_odBoxOk 28
      ⟨38, 40, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_12 :
    pcp123_odBoxOk 28
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_13 :
    pcp123_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_14 :
    pcp123_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od28_s0_15 :
    pcp123_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 8, 1, false⟩, ⟨60, 61, 2, 18, 6, 0, false⟩,
   ⟨61, 62, 2, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 9, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩,
   ⟨36, 37, 1, 12, 5, 0, false⟩, ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 8, 1, false⟩,
   ⟨40, 42, 1, 8, 6, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp123_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 28 48 1 48 1 58 2 pcp123_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od28_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od28_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 28
        58 2 48 1) :=
  pcp123_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp123_od28_s0_boxes rfl pcp123_od28_s0_ok

theorem pcp123_od29_s0_0 :
    pcp123_odBoxOk 29
      ⟨60, 61, 2, 18, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_1 :
    pcp123_odBoxOk 29
      ⟨122, 123, 4, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_2 :
    pcp123_odBoxOk 29
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_3 :
    pcp123_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_4 :
    pcp123_odBoxOk 29
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_5 :
    pcp123_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_6 :
    pcp123_odBoxOk 29
      ⟨131, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_7 :
    pcp123_odBoxOk 29
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_8 :
    pcp123_odBoxOk 29
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_9 :
    pcp123_odBoxOk 29
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_10 :
    pcp123_odBoxOk 29
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_11 :
    pcp123_odBoxOk 29
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_12 :
    pcp123_odBoxOk 29
      ⟨149, 153, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_13 :
    pcp123_odBoxOk 29
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_14 :
    pcp123_odBoxOk 29
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_15 :
    pcp123_odBoxOk 29
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_16 :
    pcp123_odBoxOk 29
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_17 :
    pcp123_odBoxOk 29
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_18 :
    pcp123_odBoxOk 29
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_19 :
    pcp123_odBoxOk 29
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_20 :
    pcp123_odBoxOk 29
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_21 :
    pcp123_odBoxOk 29
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od29_s0_22 :
    pcp123_odBoxOk 29
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 7, 0, true⟩, ⟨122, 123, 4, 18, 7, 0, false⟩, ⟨123, 125, 4, 18, 7, 1, false⟩,
   ⟨125, 127, 4, 17, 7, 0, false⟩, ⟨127, 129, 4, 17, 7, 0, false⟩, ⟨129, 131, 4, 16, 6, 0, false⟩,
   ⟨131, 133, 4, 16, 6, 0, false⟩, ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩,
   ⟨137, 141, 4, 14, 8, 1, false⟩, ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 153, 4, 11, 7, 0, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩, ⟨157, 161, 4, 9, 6, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp123_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 29 48 1 384 8 60 2 pcp123_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od29_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od29_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 29
        60 2 384 8) :=
  pcp123_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp123_od29_s0_boxes rfl pcp123_od29_s0_ok

theorem pcp123_od30_s0_0 :
    pcp123_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_1 :
    pcp123_odBoxOk 30
      ⟨63, 64, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_2 :
    pcp123_odBoxOk 30
      ⟨64, 65, 2, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_3 :
    pcp123_odBoxOk 30
      ⟨65, 67, 2, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_4 :
    pcp123_odBoxOk 30
      ⟨67, 69, 2, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_5 :
    pcp123_odBoxOk 30
      ⟨69, 71, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_6 :
    pcp123_odBoxOk 30
      ⟨71, 73, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_7 :
    pcp123_odBoxOk 30
      ⟨73, 75, 2, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_8 :
    pcp123_odBoxOk 30
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_9 :
    pcp123_odBoxOk 30
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_10 :
    pcp123_odBoxOk 30
      ⟨79, 83, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_11 :
    pcp123_odBoxOk 30
      ⟨83, 87, 2, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_12 :
    pcp123_odBoxOk 30
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od30_s0_13 :
    pcp123_odBoxOk 30
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp123_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 3, true⟩, ⟨63, 64, 2, 17, 8, 1, false⟩, ⟨64, 65, 2, 16, 6, 0, false⟩,
   ⟨65, 67, 2, 16, 8, 1, false⟩, ⟨67, 69, 2, 15, 6, 0, false⟩, ⟨69, 71, 2, 14, 6, 0, false⟩,
   ⟨71, 73, 2, 13, 5, 0, false⟩, ⟨73, 75, 2, 12, 5, 0, false⟩, ⟨75, 77, 2, 11, 5, 0, false⟩,
   ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 83, 2, 9, 7, 0, false⟩, ⟨83, 87, 2, 7, 6, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp123_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 30 48 1 96 2 62 2 pcp123_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od30_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od30_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 30
        62 2 96 2) :=
  pcp123_oddSeg 30 62 2 (by decide) 96 2 (by decide)
    pcp123_od30_s0_boxes rfl pcp123_od30_s0_ok

theorem pcp123_od31_s0_0 :
    pcp123_odBoxOk 31
      ⟨64, 65, 2, 16, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_1 :
    pcp123_odBoxOk 31
      ⟨130, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_2 :
    pcp123_odBoxOk 31
      ⟨131, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_3 :
    pcp123_odBoxOk 31
      ⟨133, 135, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_4 :
    pcp123_odBoxOk 31
      ⟨135, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_5 :
    pcp123_odBoxOk 31
      ⟨137, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_6 :
    pcp123_odBoxOk 31
      ⟨139, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_7 :
    pcp123_odBoxOk 31
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_8 :
    pcp123_odBoxOk 31
      ⟨145, 149, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_9 :
    pcp123_odBoxOk 31
      ⟨149, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_10 :
    pcp123_odBoxOk 31
      ⟨153, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_11 :
    pcp123_odBoxOk 31
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_12 :
    pcp123_odBoxOk 31
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_13 :
    pcp123_odBoxOk 31
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_14 :
    pcp123_odBoxOk 31
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_15 :
    pcp123_odBoxOk 31
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_16 :
    pcp123_odBoxOk 31
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_17 :
    pcp123_odBoxOk 31
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_18 :
    pcp123_odBoxOk 31
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od31_s0_19 :
    pcp123_odBoxOk 31
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 7, 0, true⟩, ⟨130, 131, 4, 16, 6, 0, false⟩, ⟨131, 133, 4, 16, 7, 1, false⟩,
   ⟨133, 135, 4, 15, 7, 0, false⟩, ⟨135, 137, 4, 15, 6, 0, false⟩, ⟨137, 139, 4, 14, 6, 0, false⟩,
   ⟨139, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 8, 1, false⟩, ⟨145, 149, 4, 12, 7, 1, false⟩,
   ⟨149, 153, 4, 11, 7, 1, false⟩, ⟨153, 157, 4, 10, 7, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩,
   ⟨161, 165, 4, 8, 6, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp123_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 31 48 1 384 8 64 2 pcp123_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od31_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od31_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 31
        64 2 384 8) :=
  pcp123_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp123_od31_s0_boxes rfl pcp123_od31_s0_ok

theorem pcp123_od32_s0_0 :
    pcp123_odBoxOk 32
      ⟨66, 67, 2, 15, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_1 :
    pcp123_odBoxOk 32
      ⟨67, 68, 2, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_2 :
    pcp123_odBoxOk 32
      ⟨68, 69, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_3 :
    pcp123_odBoxOk 32
      ⟨69, 71, 2, 14, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_4 :
    pcp123_odBoxOk 32
      ⟨71, 73, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_5 :
    pcp123_odBoxOk 32
      ⟨73, 75, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_6 :
    pcp123_odBoxOk 32
      ⟨75, 77, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_7 :
    pcp123_odBoxOk 32
      ⟨77, 79, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_8 :
    pcp123_odBoxOk 32
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_9 :
    pcp123_odBoxOk 32
      ⟨81, 85, 2, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_10 :
    pcp123_odBoxOk 32
      ⟨85, 89, 2, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_11 :
    pcp123_odBoxOk 32
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od32_s0_12 :
    pcp123_odBoxOk 32
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 7, 3, true⟩, ⟨67, 68, 2, 15, 7, 1, false⟩, ⟨68, 69, 2, 14, 6, 0, false⟩,
   ⟨69, 71, 2, 14, 8, 0, false⟩, ⟨71, 73, 2, 13, 6, 0, false⟩, ⟨73, 75, 2, 12, 6, 0, false⟩,
   ⟨75, 77, 2, 11, 5, 0, false⟩, ⟨77, 79, 2, 10, 5, 0, false⟩, ⟨79, 81, 2, 9, 5, 0, false⟩,
   ⟨81, 85, 2, 8, 7, 0, false⟩, ⟨85, 89, 2, 6, 6, 0, false⟩, ⟨178, 185, 4, 4, 4, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 32 48 1 192 4 66 2 pcp123_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od32_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od32_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 32
        66 2 192 4) :=
  pcp123_oddSeg 32 66 2 (by decide) 192 4 (by decide)
    pcp123_od32_s0_boxes rfl pcp123_od32_s0_ok

theorem pcp123_od33_s0_0 :
    pcp123_odBoxOk 33
      ⟨68, 69, 2, 14, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_1 :
    pcp123_odBoxOk 33
      ⟨138, 139, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_2 :
    pcp123_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_3 :
    pcp123_odBoxOk 33
      ⟨141, 143, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_4 :
    pcp123_odBoxOk 33
      ⟨143, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_5 :
    pcp123_odBoxOk 33
      ⟨145, 149, 4, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_6 :
    pcp123_odBoxOk 33
      ⟨149, 153, 4, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_7 :
    pcp123_odBoxOk 33
      ⟨153, 157, 4, 10, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_8 :
    pcp123_odBoxOk 33
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_9 :
    pcp123_odBoxOk 33
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_10 :
    pcp123_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_11 :
    pcp123_odBoxOk 33
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_12 :
    pcp123_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_13 :
    pcp123_odBoxOk 33
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_14 :
    pcp123_odBoxOk 33
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_15 :
    pcp123_odBoxOk 33
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od33_s0_16 :
    pcp123_odBoxOk 33
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 7, 0, true⟩, ⟨138, 139, 4, 14, 6, 0, false⟩, ⟨139, 141, 4, 14, 7, 1, false⟩,
   ⟨141, 143, 4, 13, 6, 0, false⟩, ⟨143, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 9, 1, false⟩,
   ⟨149, 153, 4, 11, 7, 1, false⟩, ⟨153, 157, 4, 10, 9, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩,
   ⟨161, 165, 4, 8, 7, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp123_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 33 48 1 384 8 68 2 pcp123_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od33_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od33_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 33
        68 2 384 8) :=
  pcp123_oddSeg 33 68 2 (by decide) 384 8 (by decide)
    pcp123_od33_s0_boxes rfl pcp123_od33_s0_ok

theorem pcp123_od34_s0_0 :
    pcp123_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 3, true⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_1 :
    pcp123_odBoxOk 34
      ⟨71, 72, 2, 13, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_2 :
    pcp123_odBoxOk 34
      ⟨72, 73, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_3 :
    pcp123_odBoxOk 34
      ⟨73, 75, 2, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_4 :
    pcp123_odBoxOk 34
      ⟨75, 77, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_5 :
    pcp123_odBoxOk 34
      ⟨77, 79, 2, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_6 :
    pcp123_odBoxOk 34
      ⟨79, 81, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_7 :
    pcp123_odBoxOk 34
      ⟨81, 83, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_8 :
    pcp123_odBoxOk 34
      ⟨83, 87, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_9 :
    pcp123_odBoxOk 34
      ⟨87, 91, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od34_s0_10 :
    pcp123_odBoxOk 34
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp123_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 3, true⟩, ⟨71, 72, 2, 13, 10, 0, false⟩, ⟨72, 73, 2, 12, 6, 0, false⟩,
   ⟨73, 75, 2, 12, 7, 0, false⟩, ⟨75, 77, 2, 11, 6, 0, false⟩, ⟨77, 79, 2, 10, 6, 0, false⟩,
   ⟨79, 81, 2, 9, 5, 0, false⟩, ⟨81, 83, 2, 8, 5, 0, false⟩, ⟨83, 87, 2, 7, 7, 0, false⟩,
   ⟨87, 91, 2, 5, 5, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp123_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 34 48 1 96 2 70 2 pcp123_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od34_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od34_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 34
        70 2 96 2) :=
  pcp123_oddSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp123_od34_s0_boxes rfl pcp123_od34_s0_ok

theorem pcp123_od35_s0_0 :
    pcp123_odBoxOk 35
      ⟨72, 73, 2, 12, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_1 :
    pcp123_odBoxOk 35
      ⟨146, 147, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_2 :
    pcp123_odBoxOk 35
      ⟨147, 149, 4, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_3 :
    pcp123_odBoxOk 35
      ⟨149, 151, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_4 :
    pcp123_odBoxOk 35
      ⟨151, 155, 4, 11, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_5 :
    pcp123_odBoxOk 35
      ⟨155, 159, 4, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_6 :
    pcp123_odBoxOk 35
      ⟨159, 163, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_7 :
    pcp123_odBoxOk 35
      ⟨163, 167, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_8 :
    pcp123_odBoxOk 35
      ⟨167, 171, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_9 :
    pcp123_odBoxOk 35
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_10 :
    pcp123_odBoxOk 35
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_11 :
    pcp123_odBoxOk 35
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_12 :
    pcp123_odBoxOk 35
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od35_s0_13 :
    pcp123_odBoxOk 35
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 7, 0, true⟩, ⟨146, 147, 4, 12, 6, 0, false⟩, ⟨147, 149, 4, 12, 8, 0, false⟩,
   ⟨149, 151, 4, 11, 6, 0, false⟩, ⟨151, 155, 4, 11, 9, 1, false⟩, ⟨155, 159, 4, 10, 7, 1, false⟩,
   ⟨159, 163, 4, 9, 8, 0, false⟩, ⟨163, 167, 4, 8, 7, 0, false⟩, ⟨167, 171, 4, 7, 6, 0, false⟩,
   ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 35 48 1 192 4 72 2 pcp123_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od35_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od35_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 35
        72 2 192 4) :=
  pcp123_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp123_od35_s0_boxes rfl pcp123_od35_s0_ok

theorem pcp123_od36_s0_0 :
    pcp123_odBoxOk 36
      ⟨74, 75, 2, 11, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_1 :
    pcp123_odBoxOk 36
      ⟨75, 76, 2, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_2 :
    pcp123_odBoxOk 36
      ⟨38, 39, 1, 10, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_3 :
    pcp123_odBoxOk 36
      ⟨39, 40, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_4 :
    pcp123_odBoxOk 36
      ⟨40, 41, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_5 :
    pcp123_odBoxOk 36
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_6 :
    pcp123_odBoxOk 36
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_7 :
    pcp123_odBoxOk 36
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_8 :
    pcp123_odBoxOk 36
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od36_s0_9 :
    pcp123_odBoxOk 36
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 9, 0, true⟩, ⟨75, 76, 2, 11, 8, 0, false⟩, ⟨38, 39, 1, 10, 9, 1, false⟩,
   ⟨39, 40, 1, 9, 6, 0, false⟩, ⟨40, 41, 1, 8, 6, 0, false⟩, ⟨41, 42, 1, 7, 5, 0, false⟩,
   ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp123_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 36 48 1 96 2 74 2 pcp123_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od36_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od36_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 36
        74 2 96 2) :=
  pcp123_oddSeg 36 74 2 (by decide) 96 2 (by decide)
    pcp123_od36_s0_boxes rfl pcp123_od36_s0_ok

theorem pcp123_od37_s0_0 :
    pcp123_odBoxOk 37
      ⟨76, 77, 2, 10, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_1 :
    pcp123_odBoxOk 37
      ⟨154, 155, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_2 :
    pcp123_odBoxOk 37
      ⟨155, 157, 4, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_3 :
    pcp123_odBoxOk 37
      ⟨157, 159, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_4 :
    pcp123_odBoxOk 37
      ⟨159, 163, 4, 9, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_5 :
    pcp123_odBoxOk 37
      ⟨163, 167, 4, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_6 :
    pcp123_odBoxOk 37
      ⟨167, 171, 4, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_7 :
    pcp123_odBoxOk 37
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_8 :
    pcp123_odBoxOk 37
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_9 :
    pcp123_odBoxOk 37
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_10 :
    pcp123_odBoxOk 37
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od37_s0_11 :
    pcp123_odBoxOk 37
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od37_s0_boxes : List OddFastBox :=
  [⟨76, 77, 2, 10, 6, 0, true⟩, ⟨154, 155, 4, 10, 6, 0, false⟩, ⟨155, 157, 4, 10, 7, 0, false⟩,
   ⟨157, 159, 4, 9, 6, 0, false⟩, ⟨159, 163, 4, 9, 8, 1, false⟩, ⟨163, 167, 4, 8, 8, 0, false⟩,
   ⟨167, 171, 4, 7, 7, 0, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩,
   ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od37_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 37 48 1 192 4 76 2 pcp123_od37_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od37_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od37_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 37
        76 2 192 4) :=
  pcp123_oddSeg 37 76 2 (by decide) 192 4 (by decide)
    pcp123_od37_s0_boxes rfl pcp123_od37_s0_ok

theorem pcp123_od38_s0_0 :
    pcp123_odBoxOk 38
      ⟨78, 79, 2, 9, 8, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_1 :
    pcp123_odBoxOk 38
      ⟨79, 80, 2, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_2 :
    pcp123_odBoxOk 38
      ⟨40, 41, 1, 8, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_3 :
    pcp123_odBoxOk 38
      ⟨41, 42, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_4 :
    pcp123_odBoxOk 38
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_5 :
    pcp123_odBoxOk 38
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_6 :
    pcp123_odBoxOk 38
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od38_s0_7 :
    pcp123_odBoxOk 38
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od38_s0_boxes : List OddFastBox :=
  [⟨78, 79, 2, 9, 8, 0, true⟩, ⟨79, 80, 2, 9, 7, 0, false⟩, ⟨40, 41, 1, 8, 8, 0, false⟩,
   ⟨41, 42, 1, 7, 6, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp123_od38_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 38 48 1 48 1 78 2 pcp123_od38_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od38_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od38_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 38
        78 2 48 1) :=
  pcp123_oddSeg 38 78 2 (by decide) 48 1 (by decide)
    pcp123_od38_s0_boxes rfl pcp123_od38_s0_ok

theorem pcp123_od39_s0_0 :
    pcp123_odBoxOk 39
      ⟨80, 81, 2, 8, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_1 :
    pcp123_odBoxOk 39
      ⟨162, 163, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_2 :
    pcp123_odBoxOk 39
      ⟨163, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_3 :
    pcp123_odBoxOk 39
      ⟨165, 167, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_4 :
    pcp123_odBoxOk 39
      ⟨167, 171, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_5 :
    pcp123_odBoxOk 39
      ⟨171, 175, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_6 :
    pcp123_odBoxOk 39
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_7 :
    pcp123_odBoxOk 39
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_8 :
    pcp123_odBoxOk 39
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od39_s0_9 :
    pcp123_odBoxOk 39
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od39_s0_boxes : List OddFastBox :=
  [⟨80, 81, 2, 8, 6, 0, true⟩, ⟨162, 163, 4, 8, 6, 0, false⟩, ⟨163, 165, 4, 8, 7, 0, false⟩,
   ⟨165, 167, 4, 7, 6, 0, false⟩, ⟨167, 171, 4, 7, 7, 1, false⟩, ⟨171, 175, 4, 6, 6, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od39_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 39 48 1 192 4 80 2 pcp123_od39_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od39_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od39_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 39
        80 2 192 4) :=
  pcp123_oddSeg 39 80 2 (by decide) 192 4 (by decide)
    pcp123_od39_s0_boxes rfl pcp123_od39_s0_ok

theorem pcp123_od40_s0_0 :
    pcp123_odBoxOk 40
      ⟨82, 83, 2, 7, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od40_s0_1 :
    pcp123_odBoxOk 40
      ⟨83, 84, 2, 7, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od40_s0_2 :
    pcp123_odBoxOk 40
      ⟨42, 43, 1, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od40_s0_3 :
    pcp123_odBoxOk 40
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od40_s0_4 :
    pcp123_odBoxOk 40
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od40_s0_5 :
    pcp123_odBoxOk 40
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od40_s0_6 :
    pcp123_odBoxOk 40
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od40_s0_boxes : List OddFastBox :=
  [⟨82, 83, 2, 7, 7, 0, true⟩, ⟨83, 84, 2, 7, 7, 0, false⟩, ⟨42, 43, 1, 6, 6, 0, false⟩,
   ⟨43, 44, 1, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp123_od40_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 40 48 1 48 1 82 2 pcp123_od40_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od40_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od40_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 40
        82 2 48 1) :=
  pcp123_oddSeg 40 82 2 (by decide) 48 1 (by decide)
    pcp123_od40_s0_boxes rfl pcp123_od40_s0_ok

theorem pcp123_od41_s0_0 :
    pcp123_odBoxOk 41
      ⟨84, 85, 2, 6, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_1 :
    pcp123_odBoxOk 41
      ⟨170, 171, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_2 :
    pcp123_odBoxOk 41
      ⟨171, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_3 :
    pcp123_odBoxOk 41
      ⟨173, 175, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_4 :
    pcp123_odBoxOk 41
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_5 :
    pcp123_odBoxOk 41
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_6 :
    pcp123_odBoxOk 41
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od41_s0_7 :
    pcp123_odBoxOk 41
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp123_od41_s0_boxes : List OddFastBox :=
  [⟨84, 85, 2, 6, 6, 0, true⟩, ⟨170, 171, 4, 6, 5, 0, false⟩, ⟨171, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 175, 4, 5, 5, 0, false⟩, ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩,
   ⟨183, 187, 4, 3, 3, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp123_od41_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 41 48 1 192 4 84 2 pcp123_od41_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od41_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od41_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 41
        84 2 192 4) :=
  pcp123_oddSeg 41 84 2 (by decide) 192 4 (by decide)
    pcp123_od41_s0_boxes rfl pcp123_od41_s0_ok

theorem pcp123_od42_s0_0 :
    pcp123_odBoxOk 42
      ⟨86, 87, 2, 5, 5, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od42_s0_1 :
    pcp123_odBoxOk 42
      ⟨87, 88, 2, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od42_s0_2 :
    pcp123_odBoxOk 42
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od42_s0_3 :
    pcp123_odBoxOk 42
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od42_s0_4 :
    pcp123_odBoxOk 42
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od42_s0_5 :
    pcp123_odBoxOk 42
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od42_s0_boxes : List OddFastBox :=
  [⟨86, 87, 2, 5, 5, 0, true⟩, ⟨87, 88, 2, 5, 5, 0, false⟩, ⟨44, 45, 1, 4, 4, 0, false⟩,
   ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩, ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp123_od42_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 42 48 1 48 1 86 2 pcp123_od42_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od42_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od42_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od42_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od42_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od42_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od42_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od42_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 42
        86 2 48 1) :=
  pcp123_oddSeg 42 86 2 (by decide) 48 1 (by decide)
    pcp123_od42_s0_boxes rfl pcp123_od42_s0_ok

theorem pcp123_od43_s0_0 :
    pcp123_odBoxOk 43
      ⟨88, 89, 2, 4, 4, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od43_s0_1 :
    pcp123_odBoxOk 43
      ⟨178, 179, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od43_s0_2 :
    pcp123_odBoxOk 43
      ⟨179, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od43_s0_3 :
    pcp123_odBoxOk 43
      ⟨181, 185, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp123_od43_s0_4 :
    pcp123_odBoxOk 43
      ⟨370, 377, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od43_s0_5 :
    pcp123_odBoxOk 43
      ⟨377, 384, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od43_s0_boxes : List OddFastBox :=
  [⟨88, 89, 2, 4, 4, 0, true⟩, ⟨178, 179, 4, 4, 4, 0, false⟩, ⟨179, 181, 4, 4, 4, 0, false⟩,
   ⟨181, 185, 4, 3, 3, 1, false⟩, ⟨370, 377, 8, 2, 2, 0, false⟩, ⟨377, 384, 8, 1, 1, 0, false⟩]
theorem pcp123_od43_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 43 48 1 384 8 88 2 pcp123_od43_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od43_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od43_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od43_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od43_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od43_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od43_s0_5 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od43_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 43
        88 2 384 8) :=
  pcp123_oddSeg 43 88 2 (by decide) 384 8 (by decide)
    pcp123_od43_s0_boxes rfl pcp123_od43_s0_ok

theorem pcp123_od44_s0_0 :
    pcp123_odBoxOk 44
      ⟨90, 91, 2, 3, 3, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od44_s0_1 :
    pcp123_odBoxOk 44
      ⟨91, 92, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od44_s0_2 :
    pcp123_odBoxOk 44
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od44_s0_3 :
    pcp123_odBoxOk 44
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od44_s0_boxes : List OddFastBox :=
  [⟨90, 91, 2, 3, 3, 0, true⟩, ⟨91, 92, 2, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp123_od44_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 44 48 1 48 1 90 2 pcp123_od44_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od44_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od44_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od44_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od44_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od44_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 44
        90 2 48 1) :=
  pcp123_oddSeg 44 90 2 (by decide) 48 1 (by decide)
    pcp123_od44_s0_boxes rfl pcp123_od44_s0_ok

theorem pcp123_od45_s0_0 :
    pcp123_odBoxOk 45
      ⟨92, 93, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od45_s0_1 :
    pcp123_odBoxOk 45
      ⟨186, 187, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od45_s0_2 :
    pcp123_odBoxOk 45
      ⟨187, 189, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp123_od45_s0_3 :
    pcp123_odBoxOk 45
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od45_s0_boxes : List OddFastBox :=
  [⟨92, 93, 2, 2, 2, 0, true⟩, ⟨186, 187, 4, 2, 2, 0, false⟩, ⟨187, 189, 4, 2, 2, 0, false⟩,
   ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp123_od45_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 45 48 1 192 4 92 2 pcp123_od45_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od45_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od45_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od45_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od45_s0_3 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od45_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 45
        92 2 192 4) :=
  pcp123_oddSeg 45 92 2 (by decide) 192 4 (by decide)
    pcp123_od45_s0_boxes rfl pcp123_od45_s0_ok

theorem pcp123_od46_s0_0 :
    pcp123_odBoxOk 46
      ⟨94, 95, 2, 2, 2, 0, true⟩ = true := by
  decide +kernel
theorem pcp123_od46_s0_1 :
    pcp123_odBoxOk 46
      ⟨95, 96, 2, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp123_od46_s0_boxes : List OddFastBox :=
  [⟨94, 95, 2, 2, 2, 0, true⟩, ⟨95, 96, 2, 1, 1, 0, false⟩]
theorem pcp123_od46_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp123_pPos pcp123_pNeg pcp123_pPosCol pcp123_pNegCol
      8240 8256 22010 22035 16000 46 48 1 96 2 94 2 pcp123_od46_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp123_od46_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp123_od46_s0_1 <|
  checkOddSegFast_nil (by decide)

theorem pcp123_od46_s0 :
    OnRect 8240 8256 22010 22035 16000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp123_alpha 48 1 46
        94 2 96 2) :=
  pcp123_oddSeg 46 94 2 (by decide) 96 2 (by decide)
    pcp123_od46_s0_boxes rfl pcp123_od46_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
