/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 17 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od26_s0_0 :
    pcp002_odBoxOk 26
      ⟨108, 109, 4, 21, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_1 :
    pcp002_odBoxOk 26
      ⟨109, 110, 4, 21, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_2 :
    pcp002_odBoxOk 26
      ⟨110, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_3 :
    pcp002_odBoxOk 26
      ⟨111, 113, 4, 21, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_4 :
    pcp002_odBoxOk 26
      ⟨113, 115, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_5 :
    pcp002_odBoxOk 26
      ⟨115, 117, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_6 :
    pcp002_odBoxOk 26
      ⟨117, 119, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_7 :
    pcp002_odBoxOk 26
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_8 :
    pcp002_odBoxOk 26
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_9 :
    pcp002_odBoxOk 26
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_10 :
    pcp002_odBoxOk 26
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_11 :
    pcp002_odBoxOk 26
      ⟨127, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_12 :
    pcp002_odBoxOk 26
      ⟨129, 131, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_13 :
    pcp002_odBoxOk 26
      ⟨131, 135, 4, 16, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_14 :
    pcp002_odBoxOk 26
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_15 :
    pcp002_odBoxOk 26
      ⟨139, 143, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_16 :
    pcp002_odBoxOk 26
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_17 :
    pcp002_odBoxOk 26
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_18 :
    pcp002_odBoxOk 26
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_19 :
    pcp002_odBoxOk 26
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_20 :
    pcp002_odBoxOk 26
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_21 :
    pcp002_odBoxOk 26
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_22 :
    pcp002_odBoxOk 26
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_23 :
    pcp002_odBoxOk 26
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_24 :
    pcp002_odBoxOk 26
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_25 :
    pcp002_odBoxOk 26
      ⟨179, 187, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od26_s0_26 :
    pcp002_odBoxOk 26
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od26_s0_boxes : List OddFastBox :=
  [⟨108, 109, 4, 21, 7, 1, true⟩, ⟨109, 110, 4, 21, 6, 1, true⟩, ⟨110, 111, 4, 21, 6, 1, false⟩,
   ⟨111, 113, 4, 21, 9, 1, false⟩, ⟨113, 115, 4, 20, 7, 1, false⟩, ⟨115, 117, 4, 20, 7, 1, false⟩,
   ⟨117, 119, 4, 19, 7, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 7, 0, false⟩,
   ⟨129, 131, 4, 16, 6, 0, false⟩, ⟨131, 135, 4, 16, 9, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩,
   ⟨139, 143, 4, 14, 7, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 6, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 187, 4, 4, 4, 0, false⟩, ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 26 48 1 192 4 108 4 pcp002_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od26_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od26_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 26
        108 4 192 4) :=
  pcp002_oddSeg 26 108 4 (by decide) 192 4 (by decide)
    pcp002_od26_s0_boxes rfl pcp002_od26_s0_ok

theorem pcp002_od27_s0_0 :
    pcp002_odBoxOk 27
      ⟨112, 113, 4, 20, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_1 :
    pcp002_odBoxOk 27
      ⟨113, 115, 4, 20, 18, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_2 :
    pcp002_odBoxOk 27
      ⟨115, 117, 4, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_3 :
    pcp002_odBoxOk 27
      ⟨117, 119, 4, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_4 :
    pcp002_odBoxOk 27
      ⟨119, 121, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_5 :
    pcp002_odBoxOk 27
      ⟨121, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_6 :
    pcp002_odBoxOk 27
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_7 :
    pcp002_odBoxOk 27
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_8 :
    pcp002_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_9 :
    pcp002_odBoxOk 27
      ⟨133, 137, 4, 15, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_10 :
    pcp002_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_11 :
    pcp002_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_12 :
    pcp002_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_13 :
    pcp002_odBoxOk 27
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_14 :
    pcp002_odBoxOk 27
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_15 :
    pcp002_odBoxOk 27
      ⟨157, 161, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_16 :
    pcp002_odBoxOk 27
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_17 :
    pcp002_odBoxOk 27
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_18 :
    pcp002_odBoxOk 27
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_19 :
    pcp002_odBoxOk 27
      ⟨173, 181, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_20 :
    pcp002_odBoxOk 27
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od27_s0_21 :
    pcp002_odBoxOk 27
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od27_s0_boxes : List OddFastBox :=
  [⟨112, 113, 4, 20, 6, 1, true⟩, ⟨113, 115, 4, 20, 18, 1, true⟩, ⟨115, 117, 4, 20, 8, 1, false⟩,
   ⟨117, 119, 4, 19, 7, 1, false⟩, ⟨119, 121, 4, 19, 6, 1, false⟩, ⟨121, 123, 4, 18, 6, 1, false⟩,
   ⟨123, 125, 4, 18, 6, 1, false⟩, ⟨125, 129, 4, 17, 8, 1, false⟩, ⟨129, 133, 4, 16, 7, 1, false⟩,
   ⟨133, 137, 4, 15, 8, 0, false⟩, ⟨137, 141, 4, 14, 7, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩,
   ⟨145, 149, 4, 12, 6, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩, ⟨153, 157, 4, 10, 6, 0, false⟩,
   ⟨157, 161, 4, 9, 6, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩, ⟨165, 169, 4, 7, 5, 0, false⟩,
   ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 181, 4, 5, 5, 1, false⟩, ⟨362, 373, 8, 3, 3, 0, false⟩,
   ⟨373, 384, 8, 2, 2, 0, false⟩]
theorem pcp002_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 27 48 1 384 8 112 4 pcp002_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od27_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od27_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 27
        112 4 384 8) :=
  pcp002_oddSeg 27 112 4 (by decide) 384 8 (by decide)
    pcp002_od27_s0_boxes rfl pcp002_od27_s0_ok

theorem pcp002_od28_s0_0 :
    pcp002_odBoxOk 28
      ⟨58, 59, 2, 19, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_1 :
    pcp002_odBoxOk 28
      ⟨118, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_2 :
    pcp002_odBoxOk 28
      ⟨119, 121, 4, 19, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_3 :
    pcp002_odBoxOk 28
      ⟨121, 123, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_4 :
    pcp002_odBoxOk 28
      ⟨123, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_5 :
    pcp002_odBoxOk 28
      ⟨125, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_6 :
    pcp002_odBoxOk 28
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_7 :
    pcp002_odBoxOk 28
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_8 :
    pcp002_odBoxOk 28
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_9 :
    pcp002_odBoxOk 28
      ⟨133, 135, 4, 15, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_10 :
    pcp002_odBoxOk 28
      ⟨135, 137, 4, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_11 :
    pcp002_odBoxOk 28
      ⟨137, 141, 4, 14, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_12 :
    pcp002_odBoxOk 28
      ⟨141, 145, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_13 :
    pcp002_odBoxOk 28
      ⟨145, 149, 4, 12, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_14 :
    pcp002_odBoxOk 28
      ⟨149, 153, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_15 :
    pcp002_odBoxOk 28
      ⟨153, 157, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_16 :
    pcp002_odBoxOk 28
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_17 :
    pcp002_odBoxOk 28
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_18 :
    pcp002_odBoxOk 28
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_19 :
    pcp002_odBoxOk 28
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_20 :
    pcp002_odBoxOk 28
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_21 :
    pcp002_odBoxOk 28
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_22 :
    pcp002_odBoxOk 28
      ⟨181, 189, 4, 3, 3, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od28_s0_23 :
    pcp002_odBoxOk 28
      ⟨189, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp002_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 11, 4, true⟩, ⟨118, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 8, 1, false⟩,
   ⟨121, 123, 4, 18, 7, 1, false⟩, ⟨123, 125, 4, 18, 7, 1, false⟩, ⟨125, 127, 4, 17, 6, 1, false⟩,
   ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 5, 1, false⟩, ⟨135, 137, 4, 15, 7, 0, false⟩, ⟨137, 141, 4, 14, 8, 1, false⟩,
   ⟨141, 145, 4, 13, 7, 1, false⟩, ⟨145, 149, 4, 12, 7, 0, false⟩, ⟨149, 153, 4, 11, 6, 0, false⟩,
   ⟨153, 157, 4, 10, 6, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 189, 4, 3, 3, 1, false⟩, ⟨189, 192, 4, 1, 1, 0, false⟩]
theorem pcp002_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 28 48 1 192 4 58 2 pcp002_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od28_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od28_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 28
        58 2 192 4) :=
  pcp002_oddSeg 28 58 2 (by decide) 192 4 (by decide)
    pcp002_od28_s0_boxes rfl pcp002_od28_s0_ok

theorem pcp002_od29_s0_0 :
    pcp002_odBoxOk 29
      ⟨60, 61, 2, 18, 9, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_1 :
    pcp002_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_2 :
    pcp002_odBoxOk 29
      ⟨123, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_3 :
    pcp002_odBoxOk 29
      ⟨125, 127, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_4 :
    pcp002_odBoxOk 29
      ⟨127, 129, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_5 :
    pcp002_odBoxOk 29
      ⟨129, 131, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_6 :
    pcp002_odBoxOk 29
      ⟨131, 135, 4, 16, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_7 :
    pcp002_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_8 :
    pcp002_odBoxOk 29
      ⟨139, 143, 4, 14, 10, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_9 :
    pcp002_odBoxOk 29
      ⟨143, 147, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_10 :
    pcp002_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_11 :
    pcp002_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_12 :
    pcp002_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_13 :
    pcp002_odBoxOk 29
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_14 :
    pcp002_odBoxOk 29
      ⟨163, 167, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_15 :
    pcp002_odBoxOk 29
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_16 :
    pcp002_odBoxOk 29
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_17 :
    pcp002_odBoxOk 29
      ⟨175, 183, 4, 5, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_18 :
    pcp002_odBoxOk 29
      ⟨366, 375, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od29_s0_19 :
    pcp002_odBoxOk 29
      ⟨375, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 9, 4, true⟩, ⟨122, 123, 4, 18, 6, 1, false⟩, ⟨123, 125, 4, 18, 8, 1, false⟩,
   ⟨125, 127, 4, 17, 7, 1, false⟩, ⟨127, 129, 4, 17, 6, 1, false⟩, ⟨129, 131, 4, 16, 6, 1, false⟩,
   ⟨131, 135, 4, 16, 9, 1, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩,
   ⟨139, 143, 4, 14, 10, 0, false⟩, ⟨143, 147, 4, 13, 7, 0, false⟩,
   ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 6, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩,
   ⟨171, 175, 4, 6, 5, 0, false⟩, ⟨175, 183, 4, 5, 5, 1, false⟩, ⟨366, 375, 8, 3, 3, 0, false⟩,
   ⟨375, 384, 8, 2, 2, 0, false⟩]
theorem pcp002_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 29 48 1 384 8 60 2 pcp002_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od29_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od29_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 29
        60 2 384 8) :=
  pcp002_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp002_od29_s0_boxes rfl pcp002_od29_s0_ok

theorem pcp002_od30_s0_0 :
    pcp002_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_1 :
    pcp002_odBoxOk 30
      ⟨126, 127, 4, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_2 :
    pcp002_odBoxOk 30
      ⟨127, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_3 :
    pcp002_odBoxOk 30
      ⟨129, 131, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_4 :
    pcp002_odBoxOk 30
      ⟨131, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_5 :
    pcp002_odBoxOk 30
      ⟨133, 135, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_6 :
    pcp002_odBoxOk 30
      ⟨135, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_7 :
    pcp002_odBoxOk 30
      ⟨137, 139, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_8 :
    pcp002_odBoxOk 30
      ⟨139, 141, 4, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_9 :
    pcp002_odBoxOk 30
      ⟨141, 143, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_10 :
    pcp002_odBoxOk 30
      ⟨143, 147, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_11 :
    pcp002_odBoxOk 30
      ⟨147, 151, 4, 12, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_12 :
    pcp002_odBoxOk 30
      ⟨151, 155, 4, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_13 :
    pcp002_odBoxOk 30
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_14 :
    pcp002_odBoxOk 30
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_15 :
    pcp002_odBoxOk 30
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_16 :
    pcp002_odBoxOk 30
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_17 :
    pcp002_odBoxOk 30
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_18 :
    pcp002_odBoxOk 30
      ⟨175, 179, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_19 :
    pcp002_odBoxOk 30
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_20 :
    pcp002_odBoxOk 30
      ⟨183, 187, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od30_s0_21 :
    pcp002_odBoxOk 30
      ⟨187, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 4, true⟩, ⟨126, 127, 4, 17, 6, 1, false⟩, ⟨127, 129, 4, 17, 7, 1, false⟩,
   ⟨129, 131, 4, 16, 7, 1, false⟩, ⟨131, 133, 4, 16, 7, 1, false⟩, ⟨133, 135, 4, 15, 6, 1, false⟩,
   ⟨135, 137, 4, 15, 6, 1, false⟩, ⟨137, 139, 4, 14, 6, 1, false⟩, ⟨139, 141, 4, 14, 6, 1, false⟩,
   ⟨141, 143, 4, 13, 7, 0, false⟩, ⟨143, 147, 4, 13, 8, 1, false⟩, ⟨147, 151, 4, 12, 7, 1, false⟩,
   ⟨151, 155, 4, 11, 7, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 5, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 187, 4, 3, 3, 0, false⟩,
   ⟨187, 192, 4, 2, 2, 0, false⟩]
theorem pcp002_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 30 48 1 192 4 62 2 pcp002_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od30_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od30_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 30
        62 2 192 4) :=
  pcp002_oddSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp002_od30_s0_boxes rfl pcp002_od30_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
