/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 14 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od25_s0_0 :
    pcp102_odBoxOk 25
      ⟨52, 53, 2, 22, 9, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_1 :
    pcp102_odBoxOk 25
      ⟨106, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_2 :
    pcp102_odBoxOk 25
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_3 :
    pcp102_odBoxOk 25
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_4 :
    pcp102_odBoxOk 25
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_5 :
    pcp102_odBoxOk 25
      ⟨113, 115, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_6 :
    pcp102_odBoxOk 25
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_7 :
    pcp102_odBoxOk 25
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_8 :
    pcp102_odBoxOk 25
      ⟨119, 121, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_9 :
    pcp102_odBoxOk 25
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_10 :
    pcp102_odBoxOk 25
      ⟨125, 129, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_11 :
    pcp102_odBoxOk 25
      ⟨129, 133, 4, 16, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_12 :
    pcp102_odBoxOk 25
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_13 :
    pcp102_odBoxOk 25
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_14 :
    pcp102_odBoxOk 25
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_15 :
    pcp102_odBoxOk 25
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_16 :
    pcp102_odBoxOk 25
      ⟨149, 157, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_17 :
    pcp102_odBoxOk 25
      ⟨157, 165, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_18 :
    pcp102_odBoxOk 25
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_19 :
    pcp102_odBoxOk 25
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od25_s0_20 :
    pcp102_odBoxOk 25
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 9, 0, true⟩, ⟨106, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 6, 1, false⟩,
   ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩, ⟨113, 115, 4, 20, 6, 1, false⟩,
   ⟨115, 117, 4, 20, 6, 1, false⟩, ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 5, 1, false⟩,
   ⟨121, 125, 4, 18, 8, 1, false⟩, ⟨125, 129, 4, 17, 7, 1, false⟩, ⟨129, 133, 4, 16, 8, 0, false⟩,
   ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩, ⟨141, 145, 4, 13, 5, 0, false⟩,
   ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 157, 4, 11, 8, 0, false⟩, ⟨157, 165, 4, 9, 6, 0, false⟩,
   ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp102_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 25 48 1 192 4 52 2 pcp102_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od25_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od25_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 25
        52 2 192 4) :=
  pcp102_oddSeg 25 52 2 (by decide) 192 4 (by decide)
    pcp102_od25_s0_boxes rfl pcp102_od25_s0_ok

theorem pcp102_od26_s0_0 :
    pcp102_odBoxOk 26
      ⟨54, 55, 2, 21, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_1 :
    pcp102_odBoxOk 26
      ⟨55, 56, 2, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_2 :
    pcp102_odBoxOk 26
      ⟨28, 29, 1, 20, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_3 :
    pcp102_odBoxOk 26
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_4 :
    pcp102_odBoxOk 26
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_5 :
    pcp102_odBoxOk 26
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_6 :
    pcp102_odBoxOk 26
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_7 :
    pcp102_odBoxOk 26
      ⟨33, 35, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_8 :
    pcp102_odBoxOk 26
      ⟨35, 37, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_9 :
    pcp102_odBoxOk 26
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_10 :
    pcp102_odBoxOk 26
      ⟨39, 41, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_11 :
    pcp102_odBoxOk 26
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_12 :
    pcp102_odBoxOk 26
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od26_s0_13 :
    pcp102_odBoxOk 26
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od26_s0_boxes : List OddFastBox :=
  [⟨54, 55, 2, 21, 7, 4, true⟩, ⟨55, 56, 2, 21, 7, 1, false⟩, ⟨28, 29, 1, 20, 9, 1, false⟩,
   ⟨29, 30, 1, 19, 7, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩, ⟨31, 32, 1, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 35, 1, 15, 7, 1, false⟩, ⟨35, 37, 1, 13, 6, 0, false⟩,
   ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 5, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp102_od26_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 26 48 1 48 1 54 2 pcp102_od26_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od26_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od26_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 26
        54 2 48 1) :=
  pcp102_oddSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp102_od26_s0_boxes rfl pcp102_od26_s0_ok

theorem pcp102_od27_s0_0 :
    pcp102_odBoxOk 27
      ⟨56, 57, 2, 20, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_1 :
    pcp102_odBoxOk 27
      ⟨114, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_2 :
    pcp102_odBoxOk 27
      ⟨115, 117, 4, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_3 :
    pcp102_odBoxOk 27
      ⟨117, 119, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_4 :
    pcp102_odBoxOk 27
      ⟨119, 121, 4, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_5 :
    pcp102_odBoxOk 27
      ⟨121, 125, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_6 :
    pcp102_odBoxOk 27
      ⟨125, 129, 4, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_7 :
    pcp102_odBoxOk 27
      ⟨129, 133, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_8 :
    pcp102_odBoxOk 27
      ⟨133, 137, 4, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_9 :
    pcp102_odBoxOk 27
      ⟨137, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_10 :
    pcp102_odBoxOk 27
      ⟨141, 145, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_11 :
    pcp102_odBoxOk 27
      ⟨145, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_12 :
    pcp102_odBoxOk 27
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_13 :
    pcp102_odBoxOk 27
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_14 :
    pcp102_odBoxOk 27
      ⟨157, 165, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_15 :
    pcp102_odBoxOk 27
      ⟨165, 173, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_16 :
    pcp102_odBoxOk 27
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od27_s0_17 :
    pcp102_odBoxOk 27
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od27_s0_boxes : List OddFastBox :=
  [⟨56, 57, 2, 20, 7, 0, true⟩, ⟨114, 115, 4, 20, 5, 1, false⟩, ⟨115, 117, 4, 20, 6, 1, false⟩,
   ⟨117, 119, 4, 19, 6, 1, false⟩, ⟨119, 121, 4, 19, 5, 1, false⟩, ⟨121, 125, 4, 18, 8, 1, false⟩,
   ⟨125, 129, 4, 17, 8, 1, false⟩, ⟨129, 133, 4, 16, 7, 1, false⟩, ⟨133, 137, 4, 15, 6, 1, false⟩,
   ⟨137, 141, 4, 14, 7, 0, false⟩, ⟨141, 145, 4, 13, 6, 0, false⟩, ⟨145, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 5, 0, false⟩, ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 165, 4, 9, 7, 0, false⟩,
   ⟨165, 173, 4, 7, 6, 0, false⟩, ⟨173, 181, 4, 5, 5, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp102_od27_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 27 48 1 192 4 56 2 pcp102_od27_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od27_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od27_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 27
        56 2 192 4) :=
  pcp102_oddSeg 27 56 2 (by decide) 192 4 (by decide)
    pcp102_od27_s0_boxes rfl pcp102_od27_s0_ok

theorem pcp102_od28_s0_0 :
    pcp102_odBoxOk 28
      ⟨58, 59, 2, 19, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_1 :
    pcp102_odBoxOk 28
      ⟨59, 60, 2, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_2 :
    pcp102_odBoxOk 28
      ⟨30, 31, 1, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_3 :
    pcp102_odBoxOk 28
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_4 :
    pcp102_odBoxOk 28
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_5 :
    pcp102_odBoxOk 28
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_6 :
    pcp102_odBoxOk 28
      ⟨34, 36, 1, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_7 :
    pcp102_odBoxOk 28
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_8 :
    pcp102_odBoxOk 28
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_9 :
    pcp102_odBoxOk 28
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_10 :
    pcp102_odBoxOk 28
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_11 :
    pcp102_odBoxOk 28
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od28_s0_12 :
    pcp102_odBoxOk 28
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od28_s0_boxes : List OddFastBox :=
  [⟨58, 59, 2, 19, 7, 4, true⟩, ⟨59, 60, 2, 19, 6, 1, false⟩, ⟨30, 31, 1, 18, 8, 1, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 36, 1, 14, 7, 1, false⟩, ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp102_od28_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 28 48 1 48 1 58 2 pcp102_od28_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od28_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od28_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 28
        58 2 48 1) :=
  pcp102_oddSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp102_od28_s0_boxes rfl pcp102_od28_s0_ok

theorem pcp102_od29_s0_0 :
    pcp102_odBoxOk 29
      ⟨60, 61, 2, 18, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_1 :
    pcp102_odBoxOk 29
      ⟨122, 123, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_2 :
    pcp102_odBoxOk 29
      ⟨123, 125, 4, 18, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_3 :
    pcp102_odBoxOk 29
      ⟨125, 127, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_4 :
    pcp102_odBoxOk 29
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_5 :
    pcp102_odBoxOk 29
      ⟨131, 135, 4, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_6 :
    pcp102_odBoxOk 29
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_7 :
    pcp102_odBoxOk 29
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_8 :
    pcp102_odBoxOk 29
      ⟨143, 147, 4, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_9 :
    pcp102_odBoxOk 29
      ⟨147, 151, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_10 :
    pcp102_odBoxOk 29
      ⟨151, 155, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_11 :
    pcp102_odBoxOk 29
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_12 :
    pcp102_odBoxOk 29
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_13 :
    pcp102_odBoxOk 29
      ⟨163, 171, 4, 8, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_14 :
    pcp102_odBoxOk 29
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_15 :
    pcp102_odBoxOk 29
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od29_s0_16 :
    pcp102_odBoxOk 29
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od29_s0_boxes : List OddFastBox :=
  [⟨60, 61, 2, 18, 6, 0, true⟩, ⟨122, 123, 4, 18, 6, 0, false⟩, ⟨123, 125, 4, 18, 6, 1, false⟩,
   ⟨125, 127, 4, 17, 6, 0, false⟩, ⟨127, 131, 4, 17, 7, 1, false⟩, ⟨131, 135, 4, 16, 7, 1, false⟩,
   ⟨135, 139, 4, 15, 7, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩, ⟨143, 147, 4, 13, 6, 1, false⟩,
   ⟨147, 151, 4, 12, 6, 0, false⟩, ⟨151, 155, 4, 11, 6, 0, false⟩, ⟨155, 159, 4, 10, 6, 0, false⟩,
   ⟨159, 163, 4, 9, 5, 0, false⟩, ⟨163, 171, 4, 8, 7, 1, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩,
   ⟨358, 371, 8, 4, 4, 0, false⟩, ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp102_od29_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 29 48 1 384 8 60 2 pcp102_od29_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od29_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od29_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 29
        60 2 384 8) :=
  pcp102_oddSeg 29 60 2 (by decide) 384 8 (by decide)
    pcp102_od29_s0_boxes rfl pcp102_od29_s0_ok

theorem pcp102_od30_s0_0 :
    pcp102_odBoxOk 30
      ⟨62, 63, 2, 17, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_1 :
    pcp102_odBoxOk 30
      ⟨63, 64, 2, 17, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_2 :
    pcp102_odBoxOk 30
      ⟨32, 33, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_3 :
    pcp102_odBoxOk 30
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_4 :
    pcp102_odBoxOk 30
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_5 :
    pcp102_odBoxOk 30
      ⟨35, 37, 1, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_6 :
    pcp102_odBoxOk 30
      ⟨37, 39, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_7 :
    pcp102_odBoxOk 30
      ⟨39, 41, 1, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_8 :
    pcp102_odBoxOk 30
      ⟨41, 43, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_9 :
    pcp102_odBoxOk 30
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od30_s0_10 :
    pcp102_odBoxOk 30
      ⟨45, 48, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od30_s0_boxes : List OddFastBox :=
  [⟨62, 63, 2, 17, 8, 1, true⟩, ⟨63, 64, 2, 17, 6, 1, false⟩, ⟨32, 33, 1, 16, 7, 1, false⟩,
   ⟨33, 34, 1, 15, 6, 0, false⟩, ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 37, 1, 13, 8, 1, false⟩,
   ⟨37, 39, 1, 11, 6, 0, false⟩, ⟨39, 41, 1, 9, 6, 0, false⟩, ⟨41, 43, 1, 7, 5, 0, false⟩,
   ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨45, 48, 1, 3, 3, 0, false⟩]
theorem pcp102_od30_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 30 48 1 48 1 62 2 pcp102_od30_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od30_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od30_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 30
        62 2 48 1) :=
  pcp102_oddSeg 30 62 2 (by decide) 48 1 (by decide)
    pcp102_od30_s0_boxes rfl pcp102_od30_s0_ok

theorem pcp102_od31_s0_0 :
    pcp102_odBoxOk 31
      ⟨64, 65, 2, 16, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_1 :
    pcp102_odBoxOk 31
      ⟨130, 131, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_2 :
    pcp102_odBoxOk 31
      ⟨131, 133, 4, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_3 :
    pcp102_odBoxOk 31
      ⟨133, 135, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_4 :
    pcp102_odBoxOk 31
      ⟨135, 139, 4, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_5 :
    pcp102_odBoxOk 31
      ⟨139, 143, 4, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_6 :
    pcp102_odBoxOk 31
      ⟨143, 147, 4, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_7 :
    pcp102_odBoxOk 31
      ⟨147, 151, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_8 :
    pcp102_odBoxOk 31
      ⟨151, 155, 4, 11, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_9 :
    pcp102_odBoxOk 31
      ⟨155, 159, 4, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_10 :
    pcp102_odBoxOk 31
      ⟨159, 163, 4, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_11 :
    pcp102_odBoxOk 31
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_12 :
    pcp102_odBoxOk 31
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_13 :
    pcp102_odBoxOk 31
      ⟨171, 179, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_14 :
    pcp102_odBoxOk 31
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od31_s0_15 :
    pcp102_odBoxOk 31
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od31_s0_boxes : List OddFastBox :=
  [⟨64, 65, 2, 16, 6, 0, true⟩, ⟨130, 131, 4, 16, 5, 0, false⟩, ⟨131, 133, 4, 16, 6, 1, false⟩,
   ⟨133, 135, 4, 15, 6, 0, false⟩, ⟨135, 139, 4, 15, 7, 1, false⟩, ⟨139, 143, 4, 14, 7, 1, false⟩,
   ⟨143, 147, 4, 13, 7, 1, false⟩, ⟨147, 151, 4, 12, 6, 1, false⟩, ⟨151, 155, 4, 11, 8, 0, false⟩,
   ⟨155, 159, 4, 10, 6, 0, false⟩, ⟨159, 163, 4, 9, 6, 0, false⟩, ⟨163, 167, 4, 8, 5, 0, false⟩,
   ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 179, 4, 6, 6, 0, false⟩, ⟨358, 371, 8, 4, 4, 0, false⟩,
   ⟨371, 384, 8, 2, 2, 0, false⟩]
theorem pcp102_od31_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 31 48 1 384 8 64 2 pcp102_od31_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od31_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od31_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 31
        64 2 384 8) :=
  pcp102_oddSeg 31 64 2 (by decide) 384 8 (by decide)
    pcp102_od31_s0_boxes rfl pcp102_od31_s0_ok

theorem pcp102_od32_s0_0 :
    pcp102_odBoxOk 32
      ⟨66, 67, 2, 15, 13, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_1 :
    pcp102_odBoxOk 32
      ⟨67, 68, 2, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_2 :
    pcp102_odBoxOk 32
      ⟨34, 35, 1, 14, 11, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_3 :
    pcp102_odBoxOk 32
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_4 :
    pcp102_odBoxOk 32
      ⟨36, 38, 1, 12, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_5 :
    pcp102_odBoxOk 32
      ⟨38, 40, 1, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_6 :
    pcp102_odBoxOk 32
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_7 :
    pcp102_odBoxOk 32
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_8 :
    pcp102_odBoxOk 32
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od32_s0_9 :
    pcp102_odBoxOk 32
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od32_s0_boxes : List OddFastBox :=
  [⟨66, 67, 2, 15, 13, 0, true⟩, ⟨67, 68, 2, 15, 6, 1, false⟩, ⟨34, 35, 1, 14, 11, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 38, 1, 12, 9, 1, false⟩, ⟨38, 40, 1, 10, 6, 0, false⟩,
   ⟨40, 42, 1, 8, 5, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩,
   ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp102_od32_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 32 48 1 48 1 66 2 pcp102_od32_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od32_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od32_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 32
        66 2 48 1) :=
  pcp102_oddSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp102_od32_s0_boxes rfl pcp102_od32_s0_ok

theorem pcp102_od33_s0_0 :
    pcp102_odBoxOk 33
      ⟨68, 69, 2, 14, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_1 :
    pcp102_odBoxOk 33
      ⟨138, 139, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_2 :
    pcp102_odBoxOk 33
      ⟨139, 141, 4, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_3 :
    pcp102_odBoxOk 33
      ⟨141, 145, 4, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_4 :
    pcp102_odBoxOk 33
      ⟨145, 149, 4, 12, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_5 :
    pcp102_odBoxOk 33
      ⟨149, 153, 4, 11, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_6 :
    pcp102_odBoxOk 33
      ⟨153, 157, 4, 10, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_7 :
    pcp102_odBoxOk 33
      ⟨157, 161, 4, 9, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_8 :
    pcp102_odBoxOk 33
      ⟨161, 165, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_9 :
    pcp102_odBoxOk 33
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_10 :
    pcp102_odBoxOk 33
      ⟨169, 173, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_11 :
    pcp102_odBoxOk 33
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_12 :
    pcp102_odBoxOk 33
      ⟨177, 185, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od33_s0_13 :
    pcp102_odBoxOk 33
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od33_s0_boxes : List OddFastBox :=
  [⟨68, 69, 2, 14, 6, 0, true⟩, ⟨138, 139, 4, 14, 5, 0, false⟩, ⟨139, 141, 4, 14, 7, 0, false⟩,
   ⟨141, 145, 4, 13, 8, 1, false⟩, ⟨145, 149, 4, 12, 6, 1, false⟩, ⟨149, 153, 4, 11, 6, 1, false⟩,
   ⟨153, 157, 4, 10, 6, 1, false⟩, ⟨157, 161, 4, 9, 8, 0, false⟩, ⟨161, 165, 4, 8, 6, 0, false⟩,
   ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 5, 0, false⟩, ⟨173, 177, 4, 5, 5, 0, false⟩,
   ⟨177, 185, 4, 4, 4, 1, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp102_od33_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 33 48 1 192 4 68 2 pcp102_od33_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od33_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od33_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 33
        68 2 192 4) :=
  pcp102_oddSeg 33 68 2 (by decide) 192 4 (by decide)
    pcp102_od33_s0_boxes rfl pcp102_od33_s0_ok

theorem pcp102_od34_s0_0 :
    pcp102_odBoxOk 34
      ⟨70, 71, 2, 13, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_1 :
    pcp102_odBoxOk 34
      ⟨71, 72, 2, 13, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_2 :
    pcp102_odBoxOk 34
      ⟨36, 37, 1, 12, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_3 :
    pcp102_odBoxOk 34
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_4 :
    pcp102_odBoxOk 34
      ⟨38, 40, 1, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_5 :
    pcp102_odBoxOk 34
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_6 :
    pcp102_odBoxOk 34
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_7 :
    pcp102_odBoxOk 34
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od34_s0_8 :
    pcp102_odBoxOk 34
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od34_s0_boxes : List OddFastBox :=
  [⟨70, 71, 2, 13, 7, 0, true⟩, ⟨71, 72, 2, 13, 8, 0, false⟩, ⟨36, 37, 1, 12, 8, 0, false⟩,
   ⟨37, 38, 1, 11, 6, 0, false⟩, ⟨38, 40, 1, 10, 8, 0, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp102_od34_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 34 48 1 48 1 70 2 pcp102_od34_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od34_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od34_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 34
        70 2 48 1) :=
  pcp102_oddSeg 34 70 2 (by decide) 48 1 (by decide)
    pcp102_od34_s0_boxes rfl pcp102_od34_s0_ok

theorem pcp102_od35_s0_0 :
    pcp102_odBoxOk 35
      ⟨72, 73, 2, 12, 6, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_1 :
    pcp102_odBoxOk 35
      ⟨146, 147, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_2 :
    pcp102_odBoxOk 35
      ⟨147, 149, 4, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_3 :
    pcp102_odBoxOk 35
      ⟨149, 153, 4, 11, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_4 :
    pcp102_odBoxOk 35
      ⟨153, 157, 4, 10, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_5 :
    pcp102_odBoxOk 35
      ⟨157, 161, 4, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_6 :
    pcp102_odBoxOk 35
      ⟨161, 165, 4, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_7 :
    pcp102_odBoxOk 35
      ⟨165, 169, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_8 :
    pcp102_odBoxOk 35
      ⟨169, 173, 4, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_9 :
    pcp102_odBoxOk 35
      ⟨173, 177, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_10 :
    pcp102_odBoxOk 35
      ⟨177, 181, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_11 :
    pcp102_odBoxOk 35
      ⟨181, 185, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od35_s0_12 :
    pcp102_odBoxOk 35
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od35_s0_boxes : List OddFastBox :=
  [⟨72, 73, 2, 12, 6, 0, true⟩, ⟨146, 147, 4, 12, 5, 0, false⟩, ⟨147, 149, 4, 12, 6, 0, false⟩,
   ⟨149, 153, 4, 11, 8, 1, false⟩, ⟨153, 157, 4, 10, 8, 0, false⟩, ⟨157, 161, 4, 9, 7, 0, false⟩,
   ⟨161, 165, 4, 8, 7, 0, false⟩, ⟨165, 169, 4, 7, 6, 0, false⟩, ⟨169, 173, 4, 6, 6, 0, false⟩,
   ⟨173, 177, 4, 5, 5, 0, false⟩, ⟨177, 181, 4, 4, 4, 0, false⟩, ⟨181, 185, 4, 3, 3, 0, false⟩,
   ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp102_od35_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 35 48 1 192 4 72 2 pcp102_od35_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od35_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od35_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 35
        72 2 192 4) :=
  pcp102_oddSeg 35 72 2 (by decide) 192 4 (by decide)
    pcp102_od35_s0_boxes rfl pcp102_od35_s0_ok

theorem pcp102_od36_s0_0 :
    pcp102_odBoxOk 36
      ⟨74, 75, 2, 11, 7, 0, true⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_1 :
    pcp102_odBoxOk 36
      ⟨75, 76, 2, 11, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_2 :
    pcp102_odBoxOk 36
      ⟨38, 39, 1, 10, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_3 :
    pcp102_odBoxOk 36
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_4 :
    pcp102_odBoxOk 36
      ⟨40, 42, 1, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_5 :
    pcp102_odBoxOk 36
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_6 :
    pcp102_odBoxOk 36
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od36_s0_7 :
    pcp102_odBoxOk 36
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od36_s0_boxes : List OddFastBox :=
  [⟨74, 75, 2, 11, 7, 0, true⟩, ⟨75, 76, 2, 11, 7, 0, false⟩, ⟨38, 39, 1, 10, 7, 0, false⟩,
   ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 42, 1, 8, 7, 0, false⟩, ⟨42, 44, 1, 6, 5, 0, false⟩,
   ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp102_od36_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 36 48 1 48 1 74 2 pcp102_od36_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od36_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od36_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 36
        74 2 48 1) :=
  pcp102_oddSeg 36 74 2 (by decide) 48 1 (by decide)
    pcp102_od36_s0_boxes rfl pcp102_od36_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
