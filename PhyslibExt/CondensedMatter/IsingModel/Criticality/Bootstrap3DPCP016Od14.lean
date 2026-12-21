/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Odd Continuum Chunk 14 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_od20_s0_0 :
    pcp016_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_1 :
    pcp016_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_2 :
    pcp016_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_3 :
    pcp016_odBoxOk 20
      ⟨45, 46, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_4 :
    pcp016_odBoxOk 20
      ⟨46, 47, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_5 :
    pcp016_odBoxOk 20
      ⟨47, 48, 2, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_6 :
    pcp016_odBoxOk 20
      ⟨48, 49, 2, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_7 :
    pcp016_odBoxOk 20
      ⟨49, 50, 2, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_8 :
    pcp016_odBoxOk 20
      ⟨50, 51, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_9 :
    pcp016_odBoxOk 20
      ⟨51, 52, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_10 :
    pcp016_odBoxOk 20
      ⟨26, 27, 1, 22, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_11 :
    pcp016_odBoxOk 20
      ⟨27, 28, 1, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_12 :
    pcp016_odBoxOk 20
      ⟨28, 29, 1, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_13 :
    pcp016_odBoxOk 20
      ⟨29, 30, 1, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_14 :
    pcp016_odBoxOk 20
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_15 :
    pcp016_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_16 :
    pcp016_odBoxOk 20
      ⟨32, 33, 1, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_17 :
    pcp016_odBoxOk 20
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_18 :
    pcp016_odBoxOk 20
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_19 :
    pcp016_odBoxOk 20
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_20 :
    pcp016_odBoxOk 20
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_21 :
    pcp016_odBoxOk 20
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_22 :
    pcp016_odBoxOk 20
      ⟨38, 40, 1, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_23 :
    pcp016_odBoxOk 20
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_24 :
    pcp016_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_25 :
    pcp016_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od20_s0_26 :
    pcp016_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨43, 44, 2, 27, 9, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 6, 1, false⟩, ⟨46, 47, 2, 25, 6, 1, false⟩, ⟨47, 48, 2, 25, 6, 1, false⟩,
   ⟨48, 49, 2, 24, 8, 0, false⟩, ⟨49, 50, 2, 24, 7, 0, false⟩, ⟨50, 51, 2, 23, 6, 0, false⟩,
   ⟨51, 52, 2, 23, 6, 0, false⟩, ⟨26, 27, 1, 22, 8, 1, false⟩, ⟨27, 28, 1, 21, 7, 1, false⟩,
   ⟨28, 29, 1, 20, 7, 0, false⟩, ⟨29, 30, 1, 19, 6, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 33, 1, 16, 5, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 7, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp016_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 20 48 1 48 1 42 2 pcp016_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od20_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od20_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 20
        42 2 48 1) :=
  pcp016_oddSeg 20 42 2 (by decide) 48 1 (by decide)
    pcp016_od20_s0_boxes rfl pcp016_od20_s0_ok

theorem pcp016_od21_s0_0 :
    pcp016_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_1 :
    pcp016_odBoxOk 21
      ⟨90, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_2 :
    pcp016_odBoxOk 21
      ⟨91, 93, 4, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_3 :
    pcp016_odBoxOk 21
      ⟨93, 95, 4, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_4 :
    pcp016_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_5 :
    pcp016_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_6 :
    pcp016_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_7 :
    pcp016_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_8 :
    pcp016_odBoxOk 21
      ⟨103, 105, 4, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_9 :
    pcp016_odBoxOk 21
      ⟨105, 107, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_10 :
    pcp016_odBoxOk 21
      ⟨107, 109, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_11 :
    pcp016_odBoxOk 21
      ⟨109, 111, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_12 :
    pcp016_odBoxOk 21
      ⟨111, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_13 :
    pcp016_odBoxOk 21
      ⟨113, 115, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_14 :
    pcp016_odBoxOk 21
      ⟨115, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_15 :
    pcp016_odBoxOk 21
      ⟨117, 121, 4, 19, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_16 :
    pcp016_odBoxOk 21
      ⟨121, 125, 4, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_17 :
    pcp016_odBoxOk 21
      ⟨125, 129, 4, 17, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_18 :
    pcp016_odBoxOk 21
      ⟨129, 133, 4, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_19 :
    pcp016_odBoxOk 21
      ⟨133, 137, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_20 :
    pcp016_odBoxOk 21
      ⟨137, 141, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_21 :
    pcp016_odBoxOk 21
      ⟨141, 145, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_22 :
    pcp016_odBoxOk 21
      ⟨145, 149, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_23 :
    pcp016_odBoxOk 21
      ⟨149, 153, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_24 :
    pcp016_odBoxOk 21
      ⟨153, 157, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_25 :
    pcp016_odBoxOk 21
      ⟨157, 161, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_26 :
    pcp016_odBoxOk 21
      ⟨161, 165, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_27 :
    pcp016_odBoxOk 21
      ⟨165, 169, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_28 :
    pcp016_odBoxOk 21
      ⟨169, 173, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_29 :
    pcp016_odBoxOk 21
      ⟨173, 177, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_30 :
    pcp016_odBoxOk 21
      ⟨177, 185, 4, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od21_s0_31 :
    pcp016_odBoxOk 21
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 4, true⟩, ⟨90, 91, 4, 26, 6, 1, false⟩, ⟨91, 93, 4, 26, 7, 1, false⟩,
   ⟨93, 95, 4, 25, 7, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 8, 0, false⟩,
   ⟨105, 107, 4, 22, 7, 0, false⟩, ⟨107, 109, 4, 22, 6, 0, false⟩, ⟨109, 111, 4, 21, 6, 0, false⟩,
   ⟨111, 113, 4, 21, 6, 0, false⟩, ⟨113, 115, 4, 20, 5, 0, false⟩, ⟨115, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 9, 1, false⟩, ⟨121, 125, 4, 18, 7, 1, false⟩, ⟨125, 129, 4, 17, 7, 0, false⟩,
   ⟨129, 133, 4, 16, 6, 0, false⟩, ⟨133, 137, 4, 15, 6, 0, false⟩, ⟨137, 141, 4, 14, 6, 0, false⟩,
   ⟨141, 145, 4, 13, 5, 0, false⟩, ⟨145, 149, 4, 12, 5, 0, false⟩, ⟨149, 153, 4, 11, 5, 0, false⟩,
   ⟨153, 157, 4, 10, 5, 0, false⟩, ⟨157, 161, 4, 9, 5, 0, false⟩, ⟨161, 165, 4, 8, 5, 0, false⟩,
   ⟨165, 169, 4, 7, 5, 0, false⟩, ⟨169, 173, 4, 6, 4, 0, false⟩, ⟨173, 177, 4, 5, 4, 0, false⟩,
   ⟨177, 185, 4, 4, 4, 1, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp016_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 21 48 1 192 4 44 2 pcp016_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od21_s0_31 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od21_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 21
        44 2 192 4) :=
  pcp016_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp016_od21_s0_boxes rfl pcp016_od21_s0_ok

theorem pcp016_od22_s0_0 :
    pcp016_odBoxOk 22
      ⟨46, 47, 2, 25, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_1 :
    pcp016_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_2 :
    pcp016_odBoxOk 22
      ⟨48, 49, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_3 :
    pcp016_odBoxOk 22
      ⟨49, 50, 2, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_4 :
    pcp016_odBoxOk 22
      ⟨50, 51, 2, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_5 :
    pcp016_odBoxOk 22
      ⟨51, 52, 2, 23, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_6 :
    pcp016_odBoxOk 22
      ⟨52, 53, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_7 :
    pcp016_odBoxOk 22
      ⟨53, 54, 2, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_8 :
    pcp016_odBoxOk 22
      ⟨27, 28, 1, 21, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_9 :
    pcp016_odBoxOk 22
      ⟨28, 29, 1, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_10 :
    pcp016_odBoxOk 22
      ⟨29, 30, 1, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_11 :
    pcp016_odBoxOk 22
      ⟨30, 31, 1, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_12 :
    pcp016_odBoxOk 22
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_13 :
    pcp016_odBoxOk 22
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_14 :
    pcp016_odBoxOk 22
      ⟨33, 34, 1, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_15 :
    pcp016_odBoxOk 22
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_16 :
    pcp016_odBoxOk 22
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_17 :
    pcp016_odBoxOk 22
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_18 :
    pcp016_odBoxOk 22
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_19 :
    pcp016_odBoxOk 22
      ⟨38, 40, 1, 10, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_20 :
    pcp016_odBoxOk 22
      ⟨40, 42, 1, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_21 :
    pcp016_odBoxOk 22
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_22 :
    pcp016_odBoxOk 22
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od22_s0_23 :
    pcp016_odBoxOk 22
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 8, 4, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 6, 1, false⟩,
   ⟨49, 50, 2, 24, 6, 1, false⟩, ⟨50, 51, 2, 23, 8, 0, false⟩, ⟨51, 52, 2, 23, 7, 0, false⟩,
   ⟨52, 53, 2, 22, 6, 0, false⟩, ⟨53, 54, 2, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 8, 1, false⟩,
   ⟨28, 29, 1, 20, 7, 1, false⟩, ⟨29, 30, 1, 19, 7, 0, false⟩, ⟨30, 31, 1, 18, 6, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 5, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 40, 1, 10, 8, 1, false⟩, ⟨40, 42, 1, 8, 6, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp016_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 22 48 1 48 1 46 2 pcp016_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od22_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od22_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 22
        46 2 48 1) :=
  pcp016_oddSeg 22 46 2 (by decide) 48 1 (by decide)
    pcp016_od22_s0_boxes rfl pcp016_od22_s0_ok

theorem pcp016_od23_s0_0 :
    pcp016_odBoxOk 23
      ⟨48, 49, 2, 24, 9, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_1 :
    pcp016_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_2 :
    pcp016_odBoxOk 23
      ⟨99, 101, 4, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_3 :
    pcp016_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_4 :
    pcp016_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_5 :
    pcp016_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_6 :
    pcp016_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_7 :
    pcp016_odBoxOk 23
      ⟨109, 111, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_8 :
    pcp016_odBoxOk 23
      ⟨111, 113, 4, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_9 :
    pcp016_odBoxOk 23
      ⟨113, 115, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_10 :
    pcp016_odBoxOk 23
      ⟨115, 117, 4, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_11 :
    pcp016_odBoxOk 23
      ⟨117, 119, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_12 :
    pcp016_odBoxOk 23
      ⟨119, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_13 :
    pcp016_odBoxOk 23
      ⟨121, 123, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_14 :
    pcp016_odBoxOk 23
      ⟨123, 127, 4, 18, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_15 :
    pcp016_odBoxOk 23
      ⟨127, 131, 4, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_16 :
    pcp016_odBoxOk 23
      ⟨131, 135, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_17 :
    pcp016_odBoxOk 23
      ⟨135, 139, 4, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_18 :
    pcp016_odBoxOk 23
      ⟨139, 143, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_19 :
    pcp016_odBoxOk 23
      ⟨143, 147, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_20 :
    pcp016_odBoxOk 23
      ⟨147, 151, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_21 :
    pcp016_odBoxOk 23
      ⟨151, 155, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_22 :
    pcp016_odBoxOk 23
      ⟨155, 159, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_23 :
    pcp016_odBoxOk 23
      ⟨159, 163, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_24 :
    pcp016_odBoxOk 23
      ⟨163, 167, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_25 :
    pcp016_odBoxOk 23
      ⟨167, 171, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_26 :
    pcp016_odBoxOk 23
      ⟨171, 175, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_27 :
    pcp016_odBoxOk 23
      ⟨175, 179, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_28 :
    pcp016_odBoxOk 23
      ⟨179, 183, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_29 :
    pcp016_odBoxOk 23
      ⟨183, 191, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od23_s0_30 :
    pcp016_odBoxOk 23
      ⟨191, 192, 4, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp016_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 9, 3, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 7, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 7, 0, false⟩, ⟨111, 113, 4, 21, 7, 0, false⟩,
   ⟨113, 115, 4, 20, 6, 0, false⟩, ⟨115, 117, 4, 20, 6, 0, false⟩, ⟨117, 119, 4, 19, 6, 0, false⟩,
   ⟨119, 121, 4, 19, 5, 0, false⟩, ⟨121, 123, 4, 18, 5, 0, false⟩, ⟨123, 127, 4, 18, 8, 1, false⟩,
   ⟨127, 131, 4, 17, 7, 1, false⟩, ⟨131, 135, 4, 16, 7, 0, false⟩, ⟨135, 139, 4, 15, 6, 0, false⟩,
   ⟨139, 143, 4, 14, 6, 0, false⟩, ⟨143, 147, 4, 13, 6, 0, false⟩, ⟨147, 151, 4, 12, 5, 0, false⟩,
   ⟨151, 155, 4, 11, 5, 0, false⟩, ⟨155, 159, 4, 10, 5, 0, false⟩, ⟨159, 163, 4, 9, 5, 0, false⟩,
   ⟨163, 167, 4, 8, 5, 0, false⟩, ⟨167, 171, 4, 7, 5, 0, false⟩, ⟨171, 175, 4, 6, 5, 0, false⟩,
   ⟨175, 179, 4, 5, 4, 0, false⟩, ⟨179, 183, 4, 4, 4, 0, false⟩, ⟨183, 191, 4, 3, 3, 0, false⟩,
   ⟨191, 192, 4, 1, 1, 0, false⟩]
theorem pcp016_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 23 48 1 192 4 48 2 pcp016_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od23_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od23_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 23
        48 2 192 4) :=
  pcp016_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp016_od23_s0_boxes rfl pcp016_od23_s0_ok

theorem pcp016_od24_s0_0 :
    pcp016_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_1 :
    pcp016_odBoxOk 24
      ⟨51, 52, 2, 23, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_2 :
    pcp016_odBoxOk 24
      ⟨52, 53, 2, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_3 :
    pcp016_odBoxOk 24
      ⟨53, 54, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_4 :
    pcp016_odBoxOk 24
      ⟨54, 55, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_5 :
    pcp016_odBoxOk 24
      ⟨55, 56, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_6 :
    pcp016_odBoxOk 24
      ⟨28, 29, 1, 20, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_7 :
    pcp016_odBoxOk 24
      ⟨29, 30, 1, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_8 :
    pcp016_odBoxOk 24
      ⟨30, 31, 1, 18, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_9 :
    pcp016_odBoxOk 24
      ⟨31, 32, 1, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_10 :
    pcp016_odBoxOk 24
      ⟨32, 33, 1, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_11 :
    pcp016_odBoxOk 24
      ⟨33, 34, 1, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_12 :
    pcp016_odBoxOk 24
      ⟨34, 35, 1, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_13 :
    pcp016_odBoxOk 24
      ⟨35, 36, 1, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_14 :
    pcp016_odBoxOk 24
      ⟨36, 37, 1, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_15 :
    pcp016_odBoxOk 24
      ⟨37, 38, 1, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_16 :
    pcp016_odBoxOk 24
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_17 :
    pcp016_odBoxOk 24
      ⟨39, 41, 1, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_18 :
    pcp016_odBoxOk 24
      ⟨41, 43, 1, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_19 :
    pcp016_odBoxOk 24
      ⟨43, 45, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_20 :
    pcp016_odBoxOk 24
      ⟨90, 93, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od24_s0_21 :
    pcp016_odBoxOk 24
      ⟨93, 96, 2, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp016_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 8, 1, false⟩, ⟨52, 53, 2, 22, 8, 0, false⟩,
   ⟨53, 54, 2, 22, 7, 0, false⟩, ⟨54, 55, 2, 21, 7, 0, false⟩, ⟨55, 56, 2, 21, 6, 0, false⟩,
   ⟨28, 29, 1, 20, 8, 1, false⟩, ⟨29, 30, 1, 19, 7, 1, false⟩, ⟨30, 31, 1, 18, 8, 0, false⟩,
   ⟨31, 32, 1, 17, 6, 0, false⟩, ⟨32, 33, 1, 16, 6, 0, false⟩, ⟨33, 34, 1, 15, 6, 0, false⟩,
   ⟨34, 35, 1, 14, 5, 0, false⟩, ⟨35, 36, 1, 13, 5, 0, false⟩, ⟨36, 37, 1, 12, 5, 0, false⟩,
   ⟨37, 38, 1, 11, 5, 0, false⟩, ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 41, 1, 9, 7, 1, false⟩,
   ⟨41, 43, 1, 7, 6, 0, false⟩, ⟨43, 45, 1, 5, 5, 0, false⟩, ⟨90, 93, 2, 3, 3, 0, false⟩,
   ⟨93, 96, 2, 2, 2, 0, false⟩]
theorem pcp016_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 24 48 1 96 2 50 2 pcp016_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od24_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od24_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 24
        50 2 96 2) :=
  pcp016_oddSeg 24 50 2 (by decide) 96 2 (by decide)
    pcp016_od24_s0_boxes rfl pcp016_od24_s0_ok

theorem pcp016_od25_s0_0 :
    pcp016_odBoxOk 25
      ⟨52, 53, 2, 22, 8, 3, true⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_1 :
    pcp016_odBoxOk 25
      ⟨53, 54, 2, 22, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_2 :
    pcp016_odBoxOk 25
      ⟨54, 55, 2, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_3 :
    pcp016_odBoxOk 25
      ⟨55, 56, 2, 21, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_4 :
    pcp016_odBoxOk 25
      ⟨56, 57, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_5 :
    pcp016_odBoxOk 25
      ⟨57, 58, 2, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_6 :
    pcp016_odBoxOk 25
      ⟨58, 59, 2, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_7 :
    pcp016_odBoxOk 25
      ⟨59, 60, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_8 :
    pcp016_odBoxOk 25
      ⟨60, 61, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_9 :
    pcp016_odBoxOk 25
      ⟨61, 62, 2, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_10 :
    pcp016_odBoxOk 25
      ⟨62, 63, 2, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_11 :
    pcp016_odBoxOk 25
      ⟨63, 64, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_12 :
    pcp016_odBoxOk 25
      ⟨32, 33, 1, 16, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_13 :
    pcp016_odBoxOk 25
      ⟨33, 34, 1, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_14 :
    pcp016_odBoxOk 25
      ⟨34, 35, 1, 14, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_15 :
    pcp016_odBoxOk 25
      ⟨35, 36, 1, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_16 :
    pcp016_odBoxOk 25
      ⟨36, 37, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_17 :
    pcp016_odBoxOk 25
      ⟨37, 38, 1, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_18 :
    pcp016_odBoxOk 25
      ⟨38, 39, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_19 :
    pcp016_odBoxOk 25
      ⟨39, 40, 1, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_20 :
    pcp016_odBoxOk 25
      ⟨40, 41, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_21 :
    pcp016_odBoxOk 25
      ⟨41, 42, 1, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_22 :
    pcp016_odBoxOk 25
      ⟨42, 43, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_23 :
    pcp016_odBoxOk 25
      ⟨43, 44, 1, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_24 :
    pcp016_odBoxOk 25
      ⟨44, 45, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_25 :
    pcp016_odBoxOk 25
      ⟨45, 46, 1, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_26 :
    pcp016_odBoxOk 25
      ⟨46, 47, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od25_s0_27 :
    pcp016_odBoxOk 25
      ⟨47, 48, 1, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp016_od25_s0_boxes : List OddFastBox :=
  [⟨52, 53, 2, 22, 8, 3, true⟩, ⟨53, 54, 2, 22, 10, 1, false⟩, ⟨54, 55, 2, 21, 6, 1, false⟩,
   ⟨55, 56, 2, 21, 9, 0, false⟩, ⟨56, 57, 2, 20, 7, 0, false⟩, ⟨57, 58, 2, 20, 7, 0, false⟩,
   ⟨58, 59, 2, 19, 7, 0, false⟩, ⟨59, 60, 2, 19, 6, 0, false⟩, ⟨60, 61, 2, 18, 6, 0, false⟩,
   ⟨61, 62, 2, 18, 6, 0, false⟩, ⟨62, 63, 2, 17, 6, 0, false⟩, ⟨63, 64, 2, 17, 5, 0, false⟩,
   ⟨32, 33, 1, 16, 8, 1, false⟩, ⟨33, 34, 1, 15, 7, 1, false⟩, ⟨34, 35, 1, 14, 7, 0, false⟩,
   ⟨35, 36, 1, 13, 6, 0, false⟩, ⟨36, 37, 1, 12, 6, 0, false⟩, ⟨37, 38, 1, 11, 6, 0, false⟩,
   ⟨38, 39, 1, 10, 5, 0, false⟩, ⟨39, 40, 1, 9, 5, 0, false⟩, ⟨40, 41, 1, 8, 5, 0, false⟩,
   ⟨41, 42, 1, 7, 5, 0, false⟩, ⟨42, 43, 1, 6, 5, 0, false⟩, ⟨43, 44, 1, 5, 5, 0, false⟩,
   ⟨44, 45, 1, 4, 4, 0, false⟩, ⟨45, 46, 1, 3, 3, 0, false⟩, ⟨46, 47, 1, 2, 2, 0, false⟩,
   ⟨47, 48, 1, 1, 1, 0, false⟩]
theorem pcp016_od25_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 25 48 1 48 1 52 2 pcp016_od25_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od25_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od25_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 25
        52 2 48 1) :=
  pcp016_oddSeg 25 52 2 (by decide) 48 1 (by decide)
    pcp016_od25_s0_boxes rfl pcp016_od25_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
