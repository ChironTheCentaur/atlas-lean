/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 13 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od19_s0_0 :
    pcp102_odBoxOk 19
      ⟨40, 41, 2, 28, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_1 :
    pcp102_odBoxOk 19
      ⟨82, 83, 4, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_2 :
    pcp102_odBoxOk 19
      ⟨83, 85, 4, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_3 :
    pcp102_odBoxOk 19
      ⟨85, 87, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_4 :
    pcp102_odBoxOk 19
      ⟨87, 89, 4, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_5 :
    pcp102_odBoxOk 19
      ⟨89, 91, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_6 :
    pcp102_odBoxOk 19
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_7 :
    pcp102_odBoxOk 19
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_8 :
    pcp102_odBoxOk 19
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_9 :
    pcp102_odBoxOk 19
      ⟨97, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_10 :
    pcp102_odBoxOk 19
      ⟨99, 101, 4, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_11 :
    pcp102_odBoxOk 19
      ⟨101, 105, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_12 :
    pcp102_odBoxOk 19
      ⟨105, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_13 :
    pcp102_odBoxOk 19
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_14 :
    pcp102_odBoxOk 19
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_15 :
    pcp102_odBoxOk 19
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_16 :
    pcp102_odBoxOk 19
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_17 :
    pcp102_odBoxOk 19
      ⟨125, 129, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_18 :
    pcp102_odBoxOk 19
      ⟨129, 137, 4, 16, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_19 :
    pcp102_odBoxOk 19
      ⟨137, 145, 4, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_20 :
    pcp102_odBoxOk 19
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_21 :
    pcp102_odBoxOk 19
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_22 :
    pcp102_odBoxOk 19
      ⟨161, 169, 4, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_23 :
    pcp102_odBoxOk 19
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od19_s0_24 :
    pcp102_odBoxOk 19
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od19_s0_boxes : List OddFastBox :=
  [⟨40, 41, 2, 28, 8, 1, true⟩, ⟨82, 83, 4, 28, 5, 1, false⟩, ⟨83, 85, 4, 28, 8, 1, false⟩,
   ⟨85, 87, 4, 27, 6, 1, false⟩, ⟨87, 89, 4, 27, 6, 1, false⟩, ⟨89, 91, 4, 26, 6, 1, false⟩,
   ⟨91, 93, 4, 26, 6, 1, false⟩, ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩,
   ⟨97, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 8, 0, false⟩, ⟨101, 105, 4, 23, 7, 1, false⟩,
   ⟨105, 109, 4, 22, 6, 1, false⟩, ⟨109, 113, 4, 21, 6, 0, false⟩, ⟨113, 117, 4, 20, 5, 0, false⟩,
   ⟨117, 121, 4, 19, 5, 0, false⟩, ⟨121, 125, 4, 18, 5, 0, false⟩, ⟨125, 129, 4, 17, 4, 0, false⟩,
   ⟨129, 137, 4, 16, 7, 0, false⟩, ⟨137, 145, 4, 14, 6, 0, false⟩, ⟨145, 153, 4, 12, 5, 0, false⟩,
   ⟨153, 161, 4, 10, 5, 0, false⟩, ⟨161, 169, 4, 8, 5, 0, false⟩, ⟨169, 177, 4, 6, 4, 0, false⟩,
   ⟨177, 192, 4, 4, 4, 0, false⟩]
theorem pcp102_od19_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 19 48 1 192 4 40 2 pcp102_od19_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od19_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od19_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 19
        40 2 192 4) :=
  pcp102_oddSeg 19 40 2 (by decide) 192 4 (by decide)
    pcp102_od19_s0_boxes rfl pcp102_od19_s0_ok

theorem pcp102_od20_s0_0 :
    pcp102_odBoxOk 20
      ⟨42, 43, 2, 27, 8, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_1 :
    pcp102_odBoxOk 20
      ⟨43, 44, 2, 27, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_2 :
    pcp102_odBoxOk 20
      ⟨44, 45, 2, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_3 :
    pcp102_odBoxOk 20
      ⟨45, 46, 2, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_4 :
    pcp102_odBoxOk 20
      ⟨23, 24, 1, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_5 :
    pcp102_odBoxOk 20
      ⟨24, 25, 1, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_6 :
    pcp102_odBoxOk 20
      ⟨25, 26, 1, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_7 :
    pcp102_odBoxOk 20
      ⟨26, 27, 1, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_8 :
    pcp102_odBoxOk 20
      ⟨27, 28, 1, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_9 :
    pcp102_odBoxOk 20
      ⟨28, 29, 1, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_10 :
    pcp102_odBoxOk 20
      ⟨29, 30, 1, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_11 :
    pcp102_odBoxOk 20
      ⟨30, 31, 1, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_12 :
    pcp102_odBoxOk 20
      ⟨31, 32, 1, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_13 :
    pcp102_odBoxOk 20
      ⟨32, 34, 1, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_14 :
    pcp102_odBoxOk 20
      ⟨34, 36, 1, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_15 :
    pcp102_odBoxOk 20
      ⟨36, 38, 1, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_16 :
    pcp102_odBoxOk 20
      ⟨38, 40, 1, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_17 :
    pcp102_odBoxOk 20
      ⟨40, 42, 1, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_18 :
    pcp102_odBoxOk 20
      ⟨42, 44, 1, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_19 :
    pcp102_odBoxOk 20
      ⟨44, 46, 1, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od20_s0_20 :
    pcp102_odBoxOk 20
      ⟨46, 48, 1, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od20_s0_boxes : List OddFastBox :=
  [⟨42, 43, 2, 27, 8, 4, true⟩, ⟨43, 44, 2, 27, 9, 1, false⟩, ⟨44, 45, 2, 26, 6, 1, false⟩,
   ⟨45, 46, 2, 26, 5, 1, false⟩, ⟨23, 24, 1, 25, 8, 1, false⟩, ⟨24, 25, 1, 24, 6, 1, false⟩,
   ⟨25, 26, 1, 23, 6, 1, false⟩, ⟨26, 27, 1, 22, 6, 0, false⟩, ⟨27, 28, 1, 21, 5, 0, false⟩,
   ⟨28, 29, 1, 20, 5, 0, false⟩, ⟨29, 30, 1, 19, 5, 0, false⟩, ⟨30, 31, 1, 18, 5, 0, false⟩,
   ⟨31, 32, 1, 17, 5, 0, false⟩, ⟨32, 34, 1, 16, 7, 1, false⟩, ⟨34, 36, 1, 14, 6, 0, false⟩,
   ⟨36, 38, 1, 12, 6, 0, false⟩, ⟨38, 40, 1, 10, 5, 0, false⟩, ⟨40, 42, 1, 8, 5, 0, false⟩,
   ⟨42, 44, 1, 6, 5, 0, false⟩, ⟨44, 46, 1, 4, 4, 0, false⟩, ⟨46, 48, 1, 2, 2, 0, false⟩]
theorem pcp102_od20_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 20 48 1 48 1 42 2 pcp102_od20_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od20_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od20_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 20
        42 2 48 1) :=
  pcp102_oddSeg 20 42 2 (by decide) 48 1 (by decide)
    pcp102_od20_s0_boxes rfl pcp102_od20_s0_ok

theorem pcp102_od21_s0_0 :
    pcp102_odBoxOk 21
      ⟨44, 45, 2, 26, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_1 :
    pcp102_odBoxOk 21
      ⟨90, 91, 4, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_2 :
    pcp102_odBoxOk 21
      ⟨91, 93, 4, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_3 :
    pcp102_odBoxOk 21
      ⟨93, 95, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_4 :
    pcp102_odBoxOk 21
      ⟨95, 97, 4, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_5 :
    pcp102_odBoxOk 21
      ⟨97, 99, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_6 :
    pcp102_odBoxOk 21
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_7 :
    pcp102_odBoxOk 21
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_8 :
    pcp102_odBoxOk 21
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_9 :
    pcp102_odBoxOk 21
      ⟨105, 107, 4, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_10 :
    pcp102_odBoxOk 21
      ⟨107, 109, 4, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_11 :
    pcp102_odBoxOk 21
      ⟨109, 113, 4, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_12 :
    pcp102_odBoxOk 21
      ⟨113, 117, 4, 20, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_13 :
    pcp102_odBoxOk 21
      ⟨117, 121, 4, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_14 :
    pcp102_odBoxOk 21
      ⟨121, 125, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_15 :
    pcp102_odBoxOk 21
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_16 :
    pcp102_odBoxOk 21
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_17 :
    pcp102_odBoxOk 21
      ⟨133, 141, 4, 15, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_18 :
    pcp102_odBoxOk 21
      ⟨141, 149, 4, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_19 :
    pcp102_odBoxOk 21
      ⟨149, 157, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_20 :
    pcp102_odBoxOk 21
      ⟨157, 165, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_21 :
    pcp102_odBoxOk 21
      ⟨165, 173, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_22 :
    pcp102_odBoxOk 21
      ⟨173, 181, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od21_s0_23 :
    pcp102_odBoxOk 21
      ⟨181, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od21_s0_boxes : List OddFastBox :=
  [⟨44, 45, 2, 26, 7, 1, true⟩, ⟨90, 91, 4, 26, 5, 1, false⟩, ⟨91, 93, 4, 26, 6, 1, false⟩,
   ⟨93, 95, 4, 25, 6, 1, false⟩, ⟨95, 97, 4, 25, 6, 1, false⟩, ⟨97, 99, 4, 24, 6, 1, false⟩,
   ⟨99, 101, 4, 24, 6, 1, false⟩, ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩,
   ⟨105, 107, 4, 22, 5, 1, false⟩, ⟨107, 109, 4, 22, 7, 0, false⟩, ⟨109, 113, 4, 21, 7, 1, false⟩,
   ⟨113, 117, 4, 20, 8, 0, false⟩, ⟨117, 121, 4, 19, 6, 0, false⟩, ⟨121, 125, 4, 18, 6, 0, false⟩,
   ⟨125, 129, 4, 17, 5, 0, false⟩, ⟨129, 133, 4, 16, 5, 0, false⟩, ⟨133, 141, 4, 15, 8, 1, false⟩,
   ⟨141, 149, 4, 13, 6, 0, false⟩, ⟨149, 157, 4, 11, 6, 0, false⟩, ⟨157, 165, 4, 9, 5, 0, false⟩,
   ⟨165, 173, 4, 7, 5, 0, false⟩, ⟨173, 181, 4, 5, 4, 0, false⟩, ⟨181, 192, 4, 3, 3, 0, false⟩]
theorem pcp102_od21_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 21 48 1 192 4 44 2 pcp102_od21_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od21_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od21_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 21
        44 2 192 4) :=
  pcp102_oddSeg 21 44 2 (by decide) 192 4 (by decide)
    pcp102_od21_s0_boxes rfl pcp102_od21_s0_ok

theorem pcp102_od22_s0_0 :
    pcp102_odBoxOk 22
      ⟨46, 47, 2, 25, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_1 :
    pcp102_odBoxOk 22
      ⟨47, 48, 2, 25, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_2 :
    pcp102_odBoxOk 22
      ⟨48, 49, 2, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_3 :
    pcp102_odBoxOk 22
      ⟨49, 51, 2, 24, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_4 :
    pcp102_odBoxOk 22
      ⟨51, 53, 2, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_5 :
    pcp102_odBoxOk 22
      ⟨53, 55, 2, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_6 :
    pcp102_odBoxOk 22
      ⟨55, 57, 2, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_7 :
    pcp102_odBoxOk 22
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_8 :
    pcp102_odBoxOk 22
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_9 :
    pcp102_odBoxOk 22
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_10 :
    pcp102_odBoxOk 22
      ⟨63, 67, 2, 17, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_11 :
    pcp102_odBoxOk 22
      ⟨67, 71, 2, 15, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_12 :
    pcp102_odBoxOk 22
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_13 :
    pcp102_odBoxOk 22
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_14 :
    pcp102_odBoxOk 22
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_15 :
    pcp102_odBoxOk 22
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_16 :
    pcp102_odBoxOk 22
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od22_s0_17 :
    pcp102_odBoxOk 22
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od22_s0_boxes : List OddFastBox :=
  [⟨46, 47, 2, 25, 7, 4, true⟩, ⟨47, 48, 2, 25, 8, 1, false⟩, ⟨48, 49, 2, 24, 5, 1, false⟩,
   ⟨49, 51, 2, 24, 8, 1, false⟩, ⟨51, 53, 2, 23, 6, 1, false⟩, ⟨53, 55, 2, 22, 7, 0, false⟩,
   ⟨55, 57, 2, 21, 6, 0, false⟩, ⟨57, 59, 2, 20, 5, 0, false⟩, ⟨59, 61, 2, 19, 5, 0, false⟩,
   ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 67, 2, 17, 8, 1, false⟩, ⟨67, 71, 2, 15, 7, 0, false⟩,
   ⟨71, 75, 2, 13, 6, 0, false⟩, ⟨75, 79, 2, 11, 5, 0, false⟩, ⟨79, 83, 2, 9, 5, 0, false⟩,
   ⟨83, 87, 2, 7, 5, 0, false⟩, ⟨87, 91, 2, 5, 4, 0, false⟩, ⟨91, 96, 2, 3, 3, 0, false⟩]
theorem pcp102_od22_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 22 48 1 96 2 46 2 pcp102_od22_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od22_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od22_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 22
        46 2 96 2) :=
  pcp102_oddSeg 22 46 2 (by decide) 96 2 (by decide)
    pcp102_od22_s0_boxes rfl pcp102_od22_s0_ok

theorem pcp102_od23_s0_0 :
    pcp102_odBoxOk 23
      ⟨48, 49, 2, 24, 6, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_1 :
    pcp102_odBoxOk 23
      ⟨98, 99, 4, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_2 :
    pcp102_odBoxOk 23
      ⟨99, 101, 4, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_3 :
    pcp102_odBoxOk 23
      ⟨101, 103, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_4 :
    pcp102_odBoxOk 23
      ⟨103, 105, 4, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_5 :
    pcp102_odBoxOk 23
      ⟨105, 107, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_6 :
    pcp102_odBoxOk 23
      ⟨107, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_7 :
    pcp102_odBoxOk 23
      ⟨109, 111, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_8 :
    pcp102_odBoxOk 23
      ⟨111, 113, 4, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_9 :
    pcp102_odBoxOk 23
      ⟨113, 115, 4, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_10 :
    pcp102_odBoxOk 23
      ⟨115, 119, 4, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_11 :
    pcp102_odBoxOk 23
      ⟨119, 123, 4, 19, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_12 :
    pcp102_odBoxOk 23
      ⟨123, 127, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_13 :
    pcp102_odBoxOk 23
      ⟨127, 131, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_14 :
    pcp102_odBoxOk 23
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_15 :
    pcp102_odBoxOk 23
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_16 :
    pcp102_odBoxOk 23
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_17 :
    pcp102_odBoxOk 23
      ⟨143, 151, 4, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_18 :
    pcp102_odBoxOk 23
      ⟨151, 159, 4, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_19 :
    pcp102_odBoxOk 23
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_20 :
    pcp102_odBoxOk 23
      ⟨167, 175, 4, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_21 :
    pcp102_odBoxOk 23
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od23_s0_22 :
    pcp102_odBoxOk 23
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od23_s0_boxes : List OddFastBox :=
  [⟨48, 49, 2, 24, 6, 1, true⟩, ⟨98, 99, 4, 24, 5, 1, false⟩, ⟨99, 101, 4, 24, 6, 1, false⟩,
   ⟨101, 103, 4, 23, 6, 1, false⟩, ⟨103, 105, 4, 23, 6, 1, false⟩, ⟨105, 107, 4, 22, 6, 1, false⟩,
   ⟨107, 109, 4, 22, 6, 1, false⟩, ⟨109, 111, 4, 21, 6, 1, false⟩, ⟨111, 113, 4, 21, 6, 1, false⟩,
   ⟨113, 115, 4, 20, 5, 1, false⟩, ⟨115, 119, 4, 20, 7, 1, false⟩, ⟨119, 123, 4, 19, 6, 1, false⟩,
   ⟨123, 127, 4, 18, 6, 0, false⟩, ⟨127, 131, 4, 17, 6, 0, false⟩, ⟨131, 135, 4, 16, 5, 0, false⟩,
   ⟨135, 139, 4, 15, 5, 0, false⟩, ⟨139, 143, 4, 14, 5, 0, false⟩, ⟨143, 151, 4, 13, 7, 0, false⟩,
   ⟨151, 159, 4, 11, 6, 0, false⟩, ⟨159, 167, 4, 9, 5, 0, false⟩, ⟨167, 175, 4, 7, 5, 0, false⟩,
   ⟨175, 183, 4, 5, 4, 0, false⟩, ⟨183, 192, 4, 3, 3, 0, false⟩]
theorem pcp102_od23_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 23 48 1 192 4 48 2 pcp102_od23_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od23_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od23_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 23
        48 2 192 4) :=
  pcp102_oddSeg 23 48 2 (by decide) 192 4 (by decide)
    pcp102_od23_s0_boxes rfl pcp102_od23_s0_ok

theorem pcp102_od24_s0_0 :
    pcp102_odBoxOk 24
      ⟨50, 51, 2, 23, 7, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_1 :
    pcp102_odBoxOk 24
      ⟨51, 52, 2, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_2 :
    pcp102_odBoxOk 24
      ⟨52, 53, 2, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_3 :
    pcp102_odBoxOk 24
      ⟨53, 55, 2, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_4 :
    pcp102_odBoxOk 24
      ⟨55, 57, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_5 :
    pcp102_odBoxOk 24
      ⟨57, 59, 2, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_6 :
    pcp102_odBoxOk 24
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_7 :
    pcp102_odBoxOk 24
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_8 :
    pcp102_odBoxOk 24
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_9 :
    pcp102_odBoxOk 24
      ⟨65, 69, 2, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_10 :
    pcp102_odBoxOk 24
      ⟨69, 73, 2, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_11 :
    pcp102_odBoxOk 24
      ⟨73, 77, 2, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_12 :
    pcp102_odBoxOk 24
      ⟨77, 81, 2, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_13 :
    pcp102_odBoxOk 24
      ⟨81, 85, 2, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_14 :
    pcp102_odBoxOk 24
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_15 :
    pcp102_odBoxOk 24
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od24_s0_16 :
    pcp102_odBoxOk 24
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp102_od24_s0_boxes : List OddFastBox :=
  [⟨50, 51, 2, 23, 7, 4, true⟩, ⟨51, 52, 2, 23, 7, 1, false⟩, ⟨52, 53, 2, 22, 5, 1, false⟩,
   ⟨53, 55, 2, 22, 7, 1, false⟩, ⟨55, 57, 2, 21, 7, 0, false⟩, ⟨57, 59, 2, 20, 6, 0, false⟩,
   ⟨59, 61, 2, 19, 5, 0, false⟩, ⟨61, 63, 2, 18, 5, 0, false⟩, ⟨63, 65, 2, 17, 5, 0, false⟩,
   ⟨65, 69, 2, 16, 7, 1, false⟩, ⟨69, 73, 2, 14, 6, 0, false⟩, ⟨73, 77, 2, 12, 6, 0, false⟩,
   ⟨77, 81, 2, 10, 5, 0, false⟩, ⟨81, 85, 2, 8, 5, 0, false⟩, ⟨85, 89, 2, 6, 5, 0, false⟩,
   ⟨178, 185, 4, 4, 4, 0, false⟩, ⟨185, 192, 4, 2, 2, 0, false⟩]
theorem pcp102_od24_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 24 48 1 192 4 50 2 pcp102_od24_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od24_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od24_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 24
        50 2 192 4) :=
  pcp102_oddSeg 24 50 2 (by decide) 192 4 (by decide)
    pcp102_od24_s0_boxes rfl pcp102_od24_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
