/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Even Continuum Chunk 12 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_ev26_s0_0 :
    pcp016_evBoxOk 26
      ⟨54, 55, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_1 :
    pcp016_evBoxOk 26
      ⟨55, 56, 2, 11, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_2 :
    pcp016_evBoxOk 26
      ⟨56, 57, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_3 :
    pcp016_evBoxOk 26
      ⟨57, 58, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_4 :
    pcp016_evBoxOk 26
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_5 :
    pcp016_evBoxOk 26
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_6 :
    pcp016_evBoxOk 26
      ⟨30, 31, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_7 :
    pcp016_evBoxOk 26
      ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_8 :
    pcp016_evBoxOk 26
      ⟨32, 33, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_9 :
    pcp016_evBoxOk 26
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_10 :
    pcp016_evBoxOk 26
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_11 :
    pcp016_evBoxOk 26
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_12 :
    pcp016_evBoxOk 26
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_13 :
    pcp016_evBoxOk 26
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_14 :
    pcp016_evBoxOk 26
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_15 :
    pcp016_evBoxOk 26
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_16 :
    pcp016_evBoxOk 26
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_17 :
    pcp016_evBoxOk 26
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_18 :
    pcp016_evBoxOk 26
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_19 :
    pcp016_evBoxOk 26
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_20 :
    pcp016_evBoxOk 26
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_21 :
    pcp016_evBoxOk 26
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_22 :
    pcp016_evBoxOk 26
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev26_s0_23 :
    pcp016_evBoxOk 26
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp016_ev26_s0_boxes : List EvenFastBox :=
  [⟨54, 55, 2, 11, 3, 1⟩, ⟨55, 56, 2, 11, 3, 1⟩, ⟨56, 57, 2, 10, 3, 1⟩, ⟨57, 58, 2, 10, 3, 1⟩,
   ⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨30, 31, 1, 9, 4, 1⟩, ⟨31, 32, 1, 9, 4, 1⟩,
   ⟨32, 33, 1, 8, 3, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩,
   ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩, ⟨39, 40, 1, 5, 3, 1⟩,
   ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩, ⟨43, 44, 1, 3, 3, 1⟩,
   ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩, ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp016_ev26_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp016_m11 pcp016_m12 pcp016_m22
      pcp016_m11Col pcp016_m12Col pcp016_m22Col
      pcp016_hsI pcp016_hσI pcp016_heI
      26 48 1 48 1 54 2 pcp016_ev26_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_20 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_21 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_22 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev26_s0_23 <|
  checkEvenSegFast_nil (by decide)

theorem pcp016_ev26_s0 :
    OnRect 515 517 1400 1402 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 26
        54 2 48 1) :=
  pcp016_evenSeg 26 54 2 (by decide) 48 1 (by decide)
    pcp016_ev26_s0_boxes rfl pcp016_ev26_s0_ok

theorem pcp016_ev28_s0_0 :
    pcp016_evBoxOk 28
      ⟨58, 59, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_1 :
    pcp016_evBoxOk 28
      ⟨59, 60, 2, 10, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_2 :
    pcp016_evBoxOk 28
      ⟨60, 61, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_3 :
    pcp016_evBoxOk 28
      ⟨61, 62, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_4 :
    pcp016_evBoxOk 28
      ⟨31, 32, 1, 9, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_5 :
    pcp016_evBoxOk 28
      ⟨32, 33, 1, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_6 :
    pcp016_evBoxOk 28
      ⟨33, 34, 1, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_7 :
    pcp016_evBoxOk 28
      ⟨34, 35, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_8 :
    pcp016_evBoxOk 28
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_9 :
    pcp016_evBoxOk 28
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_10 :
    pcp016_evBoxOk 28
      ⟨37, 38, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_11 :
    pcp016_evBoxOk 28
      ⟨38, 39, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_12 :
    pcp016_evBoxOk 28
      ⟨39, 40, 1, 5, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_13 :
    pcp016_evBoxOk 28
      ⟨40, 41, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_14 :
    pcp016_evBoxOk 28
      ⟨41, 42, 1, 4, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_15 :
    pcp016_evBoxOk 28
      ⟨42, 43, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_16 :
    pcp016_evBoxOk 28
      ⟨43, 44, 1, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_17 :
    pcp016_evBoxOk 28
      ⟨44, 45, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_18 :
    pcp016_evBoxOk 28
      ⟨45, 46, 1, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_19 :
    pcp016_evBoxOk 28
      ⟨46, 47, 1, 1, 1, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev28_s0_20 :
    pcp016_evBoxOk 28
      ⟨47, 48, 1, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp016_ev28_s0_boxes : List EvenFastBox :=
  [⟨58, 59, 2, 10, 3, 1⟩, ⟨59, 60, 2, 10, 3, 1⟩, ⟨60, 61, 2, 9, 3, 1⟩, ⟨61, 62, 2, 9, 3, 1⟩,
   ⟨31, 32, 1, 9, 4, 1⟩, ⟨32, 33, 1, 8, 4, 1⟩, ⟨33, 34, 1, 8, 3, 1⟩, ⟨34, 35, 1, 7, 3, 1⟩,
   ⟨35, 36, 1, 7, 3, 1⟩, ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 3, 1⟩, ⟨38, 39, 1, 5, 3, 1⟩,
   ⟨39, 40, 1, 5, 3, 1⟩, ⟨40, 41, 1, 4, 3, 1⟩, ⟨41, 42, 1, 4, 3, 1⟩, ⟨42, 43, 1, 3, 3, 1⟩,
   ⟨43, 44, 1, 3, 3, 1⟩, ⟨44, 45, 1, 2, 2, 1⟩, ⟨45, 46, 1, 2, 2, 1⟩, ⟨46, 47, 1, 1, 1, 1⟩,
   ⟨47, 48, 1, 1, 1, 1⟩]
theorem pcp016_ev28_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp016_m11 pcp016_m12 pcp016_m22
      pcp016_m11Col pcp016_m12Col pcp016_m22Col
      pcp016_hsI pcp016_hσI pcp016_heI
      28 48 1 48 1 58 2 pcp016_ev28_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_18 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_19 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev28_s0_20 <|
  checkEvenSegFast_nil (by decide)

theorem pcp016_ev28_s0 :
    OnRect 515 517 1400 1402 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 28
        58 2 48 1) :=
  pcp016_evenSeg 28 58 2 (by decide) 48 1 (by decide)
    pcp016_ev28_s0_boxes rfl pcp016_ev28_s0_ok

theorem pcp016_ev30_s0_0 :
    pcp016_evBoxOk 30
      ⟨62, 63, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_1 :
    pcp016_evBoxOk 30
      ⟨63, 64, 2, 9, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_2 :
    pcp016_evBoxOk 30
      ⟨64, 65, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_3 :
    pcp016_evBoxOk 30
      ⟨65, 67, 2, 8, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_4 :
    pcp016_evBoxOk 30
      ⟨67, 69, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_5 :
    pcp016_evBoxOk 30
      ⟨69, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_6 :
    pcp016_evBoxOk 30
      ⟨71, 73, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_7 :
    pcp016_evBoxOk 30
      ⟨73, 75, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_8 :
    pcp016_evBoxOk 30
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_9 :
    pcp016_evBoxOk 30
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_10 :
    pcp016_evBoxOk 30
      ⟨79, 81, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_11 :
    pcp016_evBoxOk 30
      ⟨81, 83, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_12 :
    pcp016_evBoxOk 30
      ⟨83, 85, 2, 4, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_13 :
    pcp016_evBoxOk 30
      ⟨85, 87, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_14 :
    pcp016_evBoxOk 30
      ⟨87, 89, 2, 3, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_15 :
    pcp016_evBoxOk 30
      ⟨89, 91, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_16 :
    pcp016_evBoxOk 30
      ⟨91, 93, 2, 2, 2, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_17 :
    pcp016_evBoxOk 30
      ⟨186, 189, 4, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev30_s0_18 :
    pcp016_evBoxOk 30
      ⟨189, 192, 4, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp016_ev30_s0_boxes : List EvenFastBox :=
  [⟨62, 63, 2, 9, 3, 1⟩, ⟨63, 64, 2, 9, 3, 1⟩, ⟨64, 65, 2, 8, 3, 1⟩, ⟨65, 67, 2, 8, 4, 1⟩,
   ⟨67, 69, 2, 8, 3, 1⟩, ⟨69, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 3, 1⟩, ⟨73, 75, 2, 6, 4, 0⟩,
   ⟨75, 77, 2, 6, 4, 0⟩, ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 4, 0⟩, ⟨81, 83, 2, 4, 4, 0⟩,
   ⟨83, 85, 2, 4, 4, 0⟩, ⟨85, 87, 2, 3, 3, 1⟩, ⟨87, 89, 2, 3, 3, 1⟩, ⟨89, 91, 2, 2, 2, 1⟩,
   ⟨91, 93, 2, 2, 2, 1⟩, ⟨186, 189, 4, 1, 1, 0⟩, ⟨189, 192, 4, 1, 1, 1⟩]
theorem pcp016_ev30_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp016_m11 pcp016_m12 pcp016_m22
      pcp016_m11Col pcp016_m12Col pcp016_m22Col
      pcp016_hsI pcp016_hσI pcp016_heI
      30 48 1 192 4 62 2 pcp016_ev30_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_15 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_16 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_17 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev30_s0_18 <|
  checkEvenSegFast_nil (by decide)

theorem pcp016_ev30_s0 :
    OnRect 515 517 1400 1402 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 30
        62 2 192 4) :=
  pcp016_evenSeg 30 62 2 (by decide) 192 4 (by decide)
    pcp016_ev30_s0_boxes rfl pcp016_ev30_s0_ok

theorem pcp016_ev32_s0_0 :
    pcp016_evBoxOk 32
      ⟨66, 67, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_1 :
    pcp016_evBoxOk 32
      ⟨67, 68, 2, 8, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_2 :
    pcp016_evBoxOk 32
      ⟨34, 35, 1, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_3 :
    pcp016_evBoxOk 32
      ⟨35, 36, 1, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_4 :
    pcp016_evBoxOk 32
      ⟨36, 37, 1, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_5 :
    pcp016_evBoxOk 32
      ⟨37, 38, 1, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_6 :
    pcp016_evBoxOk 32
      ⟨38, 39, 1, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_7 :
    pcp016_evBoxOk 32
      ⟨39, 40, 1, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_8 :
    pcp016_evBoxOk 32
      ⟨40, 41, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_9 :
    pcp016_evBoxOk 32
      ⟨41, 42, 1, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_10 :
    pcp016_evBoxOk 32
      ⟨42, 43, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_11 :
    pcp016_evBoxOk 32
      ⟨43, 44, 1, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_12 :
    pcp016_evBoxOk 32
      ⟨44, 45, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_13 :
    pcp016_evBoxOk 32
      ⟨45, 46, 1, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_14 :
    pcp016_evBoxOk 32
      ⟨46, 47, 1, 1, 1, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev32_s0_15 :
    pcp016_evBoxOk 32
      ⟨47, 48, 1, 1, 1, 0⟩ = true := by
  decide +kernel
def pcp016_ev32_s0_boxes : List EvenFastBox :=
  [⟨66, 67, 2, 8, 3, 1⟩, ⟨67, 68, 2, 8, 3, 1⟩, ⟨34, 35, 1, 7, 4, 1⟩, ⟨35, 36, 1, 7, 3, 1⟩,
   ⟨36, 37, 1, 6, 3, 1⟩, ⟨37, 38, 1, 6, 4, 0⟩, ⟨38, 39, 1, 5, 4, 0⟩, ⟨39, 40, 1, 5, 3, 0⟩,
   ⟨40, 41, 1, 4, 3, 0⟩, ⟨41, 42, 1, 4, 3, 0⟩, ⟨42, 43, 1, 3, 3, 0⟩, ⟨43, 44, 1, 3, 3, 0⟩,
   ⟨44, 45, 1, 2, 2, 0⟩, ⟨45, 46, 1, 2, 2, 0⟩, ⟨46, 47, 1, 1, 1, 0⟩, ⟨47, 48, 1, 1, 1, 0⟩]
theorem pcp016_ev32_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp016_m11 pcp016_m12 pcp016_m22
      pcp016_m11Col pcp016_m12Col pcp016_m22Col
      pcp016_hsI pcp016_hσI pcp016_heI
      32 48 1 48 1 66 2 pcp016_ev32_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_12 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_13 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_14 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev32_s0_15 <|
  checkEvenSegFast_nil (by decide)

theorem pcp016_ev32_s0 :
    OnRect 515 517 1400 1402 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 32
        66 2 48 1) :=
  pcp016_evenSeg 32 66 2 (by decide) 48 1 (by decide)
    pcp016_ev32_s0_boxes rfl pcp016_ev32_s0_ok

theorem pcp016_ev34_s0_0 :
    pcp016_evBoxOk 34
      ⟨70, 71, 2, 7, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_1 :
    pcp016_evBoxOk 34
      ⟨71, 73, 2, 7, 4, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_2 :
    pcp016_evBoxOk 34
      ⟨73, 75, 2, 6, 3, 1⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_3 :
    pcp016_evBoxOk 34
      ⟨75, 77, 2, 6, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_4 :
    pcp016_evBoxOk 34
      ⟨77, 79, 2, 5, 4, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_5 :
    pcp016_evBoxOk 34
      ⟨79, 81, 2, 5, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_6 :
    pcp016_evBoxOk 34
      ⟨81, 83, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_7 :
    pcp016_evBoxOk 34
      ⟨83, 85, 2, 4, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_8 :
    pcp016_evBoxOk 34
      ⟨85, 87, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_9 :
    pcp016_evBoxOk 34
      ⟨87, 89, 2, 3, 3, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_10 :
    pcp016_evBoxOk 34
      ⟨89, 91, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_11 :
    pcp016_evBoxOk 34
      ⟨91, 93, 2, 2, 2, 0⟩ = true := by
  decide +kernel
theorem pcp016_ev34_s0_12 :
    pcp016_evBoxOk 34
      ⟨93, 96, 2, 1, 1, 1⟩ = true := by
  decide +kernel
def pcp016_ev34_s0_boxes : List EvenFastBox :=
  [⟨70, 71, 2, 7, 3, 1⟩, ⟨71, 73, 2, 7, 4, 1⟩, ⟨73, 75, 2, 6, 3, 1⟩, ⟨75, 77, 2, 6, 4, 0⟩,
   ⟨77, 79, 2, 5, 4, 0⟩, ⟨79, 81, 2, 5, 3, 0⟩, ⟨81, 83, 2, 4, 3, 0⟩, ⟨83, 85, 2, 4, 3, 0⟩,
   ⟨85, 87, 2, 3, 3, 0⟩, ⟨87, 89, 2, 3, 3, 0⟩, ⟨89, 91, 2, 2, 2, 0⟩, ⟨91, 93, 2, 2, 2, 0⟩,
   ⟨93, 96, 2, 1, 1, 1⟩]
theorem pcp016_ev34_s0_ok :
    checkEvenSegFast s35_scale 11 s35_sqrt2I
      pcp016_m11 pcp016_m12 pcp016_m22
      pcp016_m11Col pcp016_m12Col pcp016_m22Col
      pcp016_hsI pcp016_hσI pcp016_heI
      34 48 1 96 2 70 2 pcp016_ev34_s0_boxes = true :=
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_0 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_1 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_2 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_3 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_4 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_5 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_6 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_7 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_8 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_9 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_10 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_11 <|
  checkEvenSegFast_cons (by decide) (by decide) pcp016_ev34_s0_12 <|
  checkEvenSegFast_nil (by decide)

theorem pcp016_ev34_s0 :
    OnRect 515 517 1400 1402 1000
      (EvenSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 34
        70 2 96 2) :=
  pcp016_evenSeg 34 70 2 (by decide) 96 2 (by decide)
    pcp016_ev34_s0_boxes rfl pcp016_ev34_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
